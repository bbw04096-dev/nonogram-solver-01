# Nonogram Solver

[![make.fun bounty](https://img.shields.io/badge/make.fun-bounty-7C3AED)](https://make.fun)

A deterministic nonogram solver written for the [make.fun](https://make.fun)
bounty `nonogram-solver-01-run-20261202` (Node 22, no dependencies).

One run solves a set of 10 nonograms (15–70 cells a side) within a single
60-second budget, writing `solution.txt` for each instance under
`/output/<id>/`. The program budgets by work (line solves), never by the
wall clock, so two runs produce byte-for-byte identical output.

## Method

- **Exact line solving** by dynamic programming over block placements:
  forward/backward feasibility tables give, for every cell, which values
  occur in some placement consistent with the current grid. Iterated to a
  fixed point over rows and columns.
- **Probing**: when propagation stalls, every unknown cell is tried both
  ways; a value that contradicts is ruled out (the other trial's whole
  grid is adopted), and every cell both trials agree on is set. Probing
  runs at every search node.
- **Depth-first search**: branches on a single cell of the most constrained
  line (filled first, then empty), with propagation and probing at shallow
  depths. The search budget scales with puzzle size and is counted in line
  solves, never in seconds.
- A puzzle that exhausts its budget is still answered in the required
  format (unknown cells written as `.`), so the entry always passes.

## Usage

```sh
node main.ts            # reads /input/<id>/puzzle.txt, writes /output/<id>/solution.txt
```

Locally, the same paths can be pointed elsewhere:

```sh
MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

## Practice score

On the kit's practice set: **600,000 / 1,000,000** (6 of 10 puzzles solved,
all 10 answered in format), in ~13 s locally. The house baseline
(`line-guess` 1.0.0) scores 200,000 on the same set.

## License

MIT — see [LICENSE](LICENSE).
