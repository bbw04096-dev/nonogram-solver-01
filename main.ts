// Nonogram solver for make.fun nonogram-solver-01-run-20261202.
// Pure JavaScript (Node 22 runs it as-is). Deterministic: no clock, no
// randomness, no environment reads. Budgets are by work (line solves),
// never by wall time, so two runs produce byte-identical output.
//
// Method: exact line solving by DP over block placements, iterated to a
// fixed point, then probing (try an unknown cell both ways; a value that
// contradicts forces the other), then DFS branching on a single cell of
// the most constrained line. Unsolved cells are written as '.' (valid
// format, 0 points for that instance) so the entry always passes format.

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
    if (!this.spend(1)) return 0;
    const n = isRow ? this.w : this.h;
    const blocks = isRow ? this.rows[idx] : this.cols[idx];
    const s = new Uint8Array(n);
    for (let i = 0; i < n; i++) s[i] = isRow ? this.cell(i, idx) : this.cell(idx, i);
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
  // Propagate to a fixed point. Returns 1 solved, 0 stalled,
  // -1 contradiction, 2 out of work (grid left in a sound partial state).
  propagate() {
    const queue = [];
    const inQ = new Uint8Array(this.w + this.h);
    const push = (isRow, idx) => {
      const k = isRow ? idx : this.h + idx;
      if (!inQ[k]) { inQ[k] = 1; queue.push(isRow ? idx : -1 - idx); }
    };
    for (let i = 0; i < this.h; i++) push(true, i);
    for (let j = 0; j < this.w; j++) push(false, j);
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
          const x = changed[c], y = changed[c + 1];
          if (isRow) push(false, x); else push(true, y);
        }
      }
    }
    return this.isSolved() ? 1 : 0;
  }
  // Try assigning cell (x,y) = v on a copy and propagate. Returns
  // 1 solved, 0 stalled-ok, -1 contradiction, 2 out of work.
  // On 1, `out.grid` holds the solved grid.
  tryAssign(x, y, v, out) {
    const copy = this.clone();
    copy.setCell(x, y, v);
    const r = copy.propagate();
    this.work = copy.work;
    if (copy.outOfWork) this.outOfWork = true;
    if (r === 1) out.grid = copy.grid;
    return r;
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
  // Probe every unknown cell of the most constrained line, both values.
  // A contradicted value forces the other. Returns 1 solved, 0 no progress,
  // -1 contradiction, 2 out of work. Repeats while it makes progress.
  probeLine() {
    let rounds = 0;
    for (;;) {
      if (this.outOfWork) return 2;
      if (this.isSolved()) return 1;
      if (++rounds > 60) return 0;
      const line = this.bestLine();
      if (!line) return this.isSolved() ? 1 : 0;
      const n = line.isRow ? this.w : this.h;
      let progress = false;
      const out = {};
      for (let i = 0; i < n; i++) {
        if (this.outOfWork) return 2;
        const x = line.isRow ? i : line.idx;
        const y = line.isRow ? line.idx : i;
        if (this.cell(x, y) !== UNKNOWN) continue;
        const rf = this.tryAssign(x, y, FILLED, out);
        if (rf === -1) {
          this.setCell(x, y, EMPTY);
          const r = this.propagate();
          if (r === -1) return -1;
          if (r === 1) return 1;
          if (r === 2) return 2;
          progress = true;
          continue;
        }
        if (rf === 2) return 2;
        const filledGrid = rf === 1 ? out.grid : null;
        const re = this.tryAssign(x, y, EMPTY, out);
        if (re === -1) {
          this.setCell(x, y, FILLED);
          const r = this.propagate();
          if (r === -1) return -1;
          if (r === 1) return 1;
          if (r === 2) return 2;
          progress = true;
          continue;
        }
        if (re === 2) return 2;
        if (filledGrid) { this.grid.set(filledGrid); return 1; }
        if (re === 1) { this.grid.set(out.grid); return 1; }
      }
      if (!progress) return this.isSolved() ? 1 : 0;
    }
  }
  // DFS with propagation + line probing at shallow depth, branching on a
  // single cell of the most constrained line. Work budget only, no clock.
  search(depth) {
    this.nodes++;
    let r = this.propagate();
    if (r === 1) return 1;
    if (r === -1) return -1;
    if (r === 2) return 2;
    if (depth <= 1) {
      r = this.probeLine();
      if (r === 1) return 1;
      if (r === -1) return -1;
      if (r === 2) return 2;
    }
    const line = this.bestLine();
    if (!line) return this.isSolved() ? 1 : 0;
    // First unknown cell of that line (deterministic order).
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
      const cr = child.search(depth + 1);
      if (cr === 1) { this.grid.set(child.grid); this.work = child.work; this.nodes = child.nodes; return 1; }
      if (cr === 2) { this.work = child.work; this.outOfWork = true; return 2; }
      this.work = Math.max(this.work, child.work);
      this.nodes = Math.max(this.nodes, child.nodes);
      if (this.outOfWork) return 2;
    }
    return -1;
  }
  solve() {
    const r = this.search(0);
    return r === 1;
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
// Small puzzles need little; the 60-70 tier gets the most, but the total
// across the set must stay far inside the 60 s wall in a slower sandbox.
function workBudgetFor(cells) {
  if (cells <= 900) return 30000;
  if (cells <= 2600) return 60000;
  return 40000;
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
