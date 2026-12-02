// Nonogram solver for make.fun nonogram-solver-01-run-20261202.
// Pure JavaScript (Node 22 runs it as-is). Deterministic: no clock, no
// randomness, no environment reads. Budgets are by work (line solves),
// never by wall time, so two runs produce byte-identical output.
//
// Method: exact line solving by DP over block placements, iterated to a
// fixed point; probing (try an unknown cell both ways, adopt a trial that
// contradicts the other, and set every cell both trials agree on), run at
// every search node; depth-first search branching on a single cell of the
// most constrained line. Unsolved cells are written as '.' (valid format,
// 0 points for that instance) so the entry always passes format.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

// ---------------------------------------------------------------- line DP
// A line has length n, blocks b[0..m-1], and per-cell states s (0/1/2).
// F[i][j]: first j blocks fit inside cells [0, i).
// G[i][j]: last j blocks fit inside cells [i, n).
// Both are computed with the mandatory one empty cell between blocks.

function lineDP(n, blocks, s) {
  const m = blocks.length;
  const F = [];
  for (let i = 0; i <= n; i++) F.push(new Uint8Array(m + 1));
  const G = [];
  for (let i = 0; i <= n; i++) G.push(new Uint8Array(m + 1));
  F[0][0] = 1;
  for (let i = 1; i <= n; i++) {
    F[i][0] = F[i - 1][0] && s[i - 1] !== FILLED ? 1 : 0;
    for (let j = 1; j <= m; j++) {
      let v = 0;
      if (F[i - 1][j] && s[i - 1] !== FILLED) v = 1;
      if (!v) {
        const b = blocks[j - 1];
        if (i >= b) {
          let ok = 1;
          for (let k = i - b; k < i; k++) if (s[k] === EMPTY) { ok = 0; break; }
          if (ok) {
            if (i - b === 0) { if (j - 1 === 0) v = 1; }
            else if (F[i - b - 1][j - 1] && s[i - b - 1] !== FILLED) v = 1;
          }
        }
      }
      F[i][j] = v;
    }
  }
  G[n][0] = 1;
  for (let i = n - 1; i >= 0; i--) {
    G[i][0] = G[i + 1][0] && s[i] !== FILLED ? 1 : 0;
    for (let j = 1; j <= m; j++) {
      let v = 0;
      if (G[i + 1][j] && s[i] !== FILLED) v = 1;
      if (!v) {
        const b = blocks[m - j];
        if (i + b <= n) {
          let ok = 1;
          for (let k = i; k < i + b; k++) if (s[k] === EMPTY) { ok = 0; break; }
          if (ok) {
            if (i + b === n) { if (j - 1 === 0) v = 1; }
            else if (G[i + b + 1][j - 1] && s[i + b] !== FILLED) v = 1;
          }
        }
      }
      G[i][j] = v;
    }
  }
  return { F, G, feasible: F[n][m] === 1 };
}

// For every cell, which values (FILLED / EMPTY) occur in some placement
// consistent with the current states. Returns null on contradiction.
function linePossibilities(n, blocks, s) {
  const { F, G, feasible } = lineDP(n, blocks, s);
  if (!feasible) return null;
  const m = blocks.length;
  const canFill = new Uint8Array(n);
  const canEmpty = new Uint8Array(n);
  for (let i = 0; i < n; i++) {
    if (s[i] === FILLED) { canFill[i] = 1; continue; }
    if (s[i] === EMPTY) { canEmpty[i] = 1; continue; }
    for (let j = 0; j <= m; j++) {
      if (F[i][j] && G[i + 1][m - j]) { canEmpty[i] = 1; break; }
    }
    for (let j = 0; j < m; j++) {
      const b = blocks[j];
      for (let p = i - b + 1; p <= i; p++) {
        if (p < 0 || p + b > n) continue;
        const beforeOk = p === 0 ? j === 0 : (F[p - 1][j] && s[p - 1] !== FILLED);
        if (!beforeOk) continue;
        let ok = 1;
        for (let k = p; k < p + b; k++) if (s[k] === EMPTY) { ok = 0; break; }
        if (!ok) continue;
        const afterOk = p + b === n ? (m - j - 1 === 0)
          : (G[p + b + 1][m - j - 1] && s[p + b] !== FILLED);
        if (afterOk) { canFill[i] = 1; break; }
      }
      if (canFill[i]) break;
    }
  }
  return { canFill, canEmpty };
}

// ------------------------------------------------------------------- puzzle
class Puzzle {
  constructor(width, height, rows, cols, workBudget) {
    this.w = width;
    this.h = height;
    this.rows = rows; // clues per row
    this.cols = cols; // clues per column
    this.grid = new Uint8Array(width * height); // 0 unknown
    this.work = 0; // line solves performed (the work budget currency)
    this.workBudget = workBudget;
    this.nodes = 0; // DFS nodes (diagnostics only)
    this.outOfWork = false;
  }
  clone() {
    const p = new Puzzle(this.w, this.h, this.rows, this.cols, this.workBudget);
    p.grid.set(this.grid);
    p.work = this.work;
    p.nodes = this.nodes;
    return p;
  }
  cell(x, y) { return this.grid[y * this.w + x]; }
  setCell(x, y, v) { this.grid[y * this.w + x] = v; }
  unknownCount() {
    let c = 0;
    for (let i = 0; i < this.grid.length; i++) if (this.grid[i] === UNKNOWN) c++;
    return c;
  }
  isSolved() { return this.unknownCount() === 0; }
  spend(n) {
    this.work += n;
    if (this.work > this.workBudget) { this.outOfWork = true; return false; }
    return true;
  }
  // Run the line solver on one line; apply forced cells. Returns:
  //  1 changed, 0 no change, -1 contradiction. `changed` collects [x, y].
  solveLine(isRow, idx, changed) {
    const n = isRow ? this.w : this.h;
    const blocks = isRow ? this.rows[idx] : this.cols[idx];
    const s = new Uint8Array(n);
    let unknown = 0;
    for (let i = 0; i < n; i++) {
      s[i] = isRow ? this.cell(i, idx) : this.cell(idx, i);
      if (s[i] === UNKNOWN) unknown++;
    }
    if (unknown === 0) return 0;
    if (!this.spend(1)) return 0;
    const poss = linePossibilities(n, blocks, s);
    if (!poss) return -1;
    let any = 0;
    for (let i = 0; i < n; i++) {
      if (s[i] !== UNKNOWN) continue;
      let v = UNKNOWN;
      if (poss.canFill[i] && !poss.canEmpty[i]) v = FILLED;
      else if (poss.canEmpty[i] && !poss.canFill[i]) v = EMPTY;
      else if (!poss.canFill[i] && !poss.canEmpty[i]) return -1;
      if (v !== UNKNOWN) {
        if (isRow) this.setCell(i, idx, v); else this.setCell(idx, i, v);
        changed.push(isRow ? i : idx, isRow ? idx : i);
        any = 1;
      }
    }
    return any;
  }
  // Propagate to a fixed point, starting from the dirty lines given
  // (null = all lines). Returns 1 solved, 0 stalled, -1 contradiction,
  // 2 out of work (grid left in a sound partial state).
  propagate(dirtyRows, dirtyCols) {
    const queue = [];
    const inQ = new Uint8Array(this.w + this.h);
    const pushR = (i) => { if (!inQ[i]) { inQ[i] = 1; queue.push(i); } };
    const pushC = (j) => {
      const k = this.h + j;
      if (!inQ[k]) { inQ[k] = 1; queue.push(-1 - j); }
    };
    if (!dirtyRows) { for (let i = 0; i < this.h; i++) pushR(i); }
    else for (let i = 0; i < this.h; i++) if (dirtyRows[i]) pushR(i);
    if (!dirtyCols) { for (let j = 0; j < this.w; j++) pushC(j); }
    else for (let j = 0; j < this.w; j++) if (dirtyCols[j]) pushC(j);
    while (queue.length) {
      const code = queue.pop();
      const isRow = code >= 0;
      const idx = isRow ? code : -1 - code;
      inQ[isRow ? idx : this.h + idx] = 0;
      const changed = [];
      const r = this.solveLine(isRow, idx, changed);
      if (r === -1) return -1;
      if (this.outOfWork) return 2;
      if (r === 1) {
        for (let c = 0; c < changed.length; c += 2) {
          if (isRow) pushC(changed[c]); else pushR(changed[c + 1]);
        }
      }
    }
    return this.isSolved() ? 1 : 0;
  }
  // Try assigning cell (x,y) = v on a copy and propagate from that cell's
  // row and column only. Returns 1 solved, 0 stalled-ok, -1 contradiction,
  // 2 out of work. `out.grid` always holds the trial grid (meaningful
  // unless the trial contradicted).
  tryAssign(x, y, v, out) {
    const copy = this.clone();
    copy.setCell(x, y, v);
    const dr = new Uint8Array(this.h); dr[y] = 1;
    const dc = new Uint8Array(this.w); dc[x] = 1;
    const r = copy.propagate(dr, dc);
    this.work = copy.work;
    if (copy.outOfWork) this.outOfWork = true;
    out.grid = copy.grid;
    return r;
  }
  // Probing: line solving, then each unknown cell tried both ways. A value
  // that contradicts is ruled out (the other trial's whole grid is
  // adopted); when neither contradicts, every cell both trials agree on is
  // set. Repeats while a pass moves anything. Returns 1 solved, 0 stuck,
  // -1 contradiction, 2 out of work.
  probe() {
    let r = this.propagate(null, null);
    if (r !== 0) return r;
    for (let moved = true; moved;) {
      moved = false;
      const outA = {}, outB = {};
      for (let cell = 0; cell < this.grid.length; cell++) {
        if (this.outOfWork) return 2;
        if (this.grid[cell] !== UNKNOWN) continue;
        const x = cell % this.w, y = (cell / this.w) | 0;
        const a = this.tryAssign(x, y, FILLED, outA);
        if (a === 2) return 2;
        if (a === 1) { this.grid.set(outA.grid); return 1; }
        const b = this.tryAssign(x, y, EMPTY, outB);
        if (b === 2) return 2;
        if (b === 1) { this.grid.set(outB.grid); return 1; }
        if (a === -1 && b === -1) return -1;
        let changed = false;
        if (a === -1) { this.grid.set(outB.grid); changed = true; }
        else if (b === -1) { this.grid.set(outA.grid); changed = true; }
        else {
          const ga = outA.grid, gb = outB.grid;
          for (let i = 0; i < this.grid.length; i++) {
            if (this.grid[i] === UNKNOWN && ga[i] !== UNKNOWN && ga[i] === gb[i]) {
              this.grid[i] = ga[i];
              changed = true;
            }
          }
          if (changed) {
            r = this.propagate(null, null);
            if (r !== 0) return r;
          }
        }
        if (changed) moved = true;
      }
    }
    return this.isSolved() ? 1 : 0;
  }
  // The most constrained line: fewest unknown cells (>0). Rows first on ties.
  bestLine() {
    let best = null;
    for (let i = 0; i < this.h; i++) {
      let u = 0;
      for (let x = 0; x < this.w; x++) if (this.cell(x, i) === UNKNOWN) u++;
      if (u > 0 && (!best || u < best.u)) best = { isRow: true, idx: i, u };
    }
    for (let j = 0; j < this.w; j++) {
      let u = 0;
      for (let y = 0; y < this.h; y++) if (this.cell(j, y) === UNKNOWN) u++;
      if (u > 0 && (!best || u < best.u)) best = { isRow: false, idx: j, u };
    }
    return best;
  }
  // DFS: probe at every node, then branch on a single cell of the most
  // constrained line. Work budget only, never the clock.
  search() {
    this.nodes++;
    let r = this.probe();
    if (r === 1) return 1;
    if (r === -1) return -1;
    if (r === 2) return 2;
    const line = this.bestLine();
    if (!line) return this.isSolved() ? 1 : 0;
    let bx = -1, by = -1;
    const n = line.isRow ? this.w : this.h;
    for (let i = 0; i < n; i++) {
      const x = line.isRow ? i : line.idx;
      const y = line.isRow ? line.idx : i;
      if (this.cell(x, y) === UNKNOWN) { bx = x; by = y; break; }
    }
    for (const v of [FILLED, EMPTY]) {
      const child = this.clone();
      child.setCell(bx, by, v);
      const cr = child.search();
      if (cr === 1) { this.grid.set(child.grid); this.work = child.work; this.nodes = child.nodes; return 1; }
      if (cr === 2) { this.work = child.work; this.outOfWork = true; return 2; }
      this.work = Math.max(this.work, child.work);
      this.nodes = Math.max(this.nodes, child.nodes);
      if (this.outOfWork) return 2;
    }
    return -1;
  }
  solve() {
    return this.search() === 1;
  }
  text() {
    const lines = [];
    for (let y = 0; y < this.h; y++) {
      let row = '';
      for (let x = 0; x < this.w; x++) row += this.cell(x, y) === FILLED ? '#' : '.';
      lines.push(row);
    }
    return lines.join('\n') + '\n';
  }
}

function parsePuzzle(text) {
  const lines = text.split('\n').filter((l) => l.length > 0);
  const [width, height] = lines[0].split(' ').map(Number);
  const parseClue = (l) => (l.trim() === '0' ? [] : l.trim().split(/\s+/).map(Number));
  const rows = [];
  const cols = [];
  for (let i = 0; i < height; i++) rows.push(parseClue(lines[1 + i]));
  for (let j = 0; j < width; j++) cols.push(parseClue(lines[1 + height + j]));
  return { width, height, rows, cols };
}

// Work budget per puzzle, by size: line solves are the cost unit.
function workBudgetFor(cells) {
  if (cells <= 900) return 30000;
  if (cells <= 2600) return 200000;
  return 60000;
}

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
  const { width, height, rows, cols } = parsePuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  const puzzle = new Puzzle(width, height, rows, cols, workBudgetFor(width * height));
  puzzle.solve();
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), puzzle.text());
}
