# Nonogram Solver — make.fun bounty entry

A nonogram (paint-by-numbers) solver written from scratch for make.fun's
"Build the best nonogram solver, 2 December 2026" bounty ($150 in USDC).

## How it works

`main.ts` (Node 22, no dependencies) reads each puzzle from
`/input/<id>/puzzle.txt` and writes `/output/<id>/solution.txt`:

- **Exact line solving** by prefix/suffix dynamic programming: every row and
  column is solved against its clue, and cells all consistent placements
  agree on are fixed.
- **Constraint propagation** over rows and columns to a fixed point, with
  dirty-line tracking.
- **Probing** (trial and error with common consequences): each unknown cell
  is tried both ways from its row and column only; a value that contradicts
  fixes the other, and cells both trials agree on are fixed too.
- **Depth-first search** with probing at every node, branching on the line
  with the fewest placements and its most balanced cell.

Everything is deterministic: all budgets are counted in line solves, never
in wall time, so two runs on the same set answer byte for byte alike. The
whole set runs in ~22 s locally, far inside the 60 s wall budget.

## Practice score

600,000 / 1,000,000 on the practice set (6 of 10 puzzles solved; the four
60–70 puzzles need a stronger search, which is in progress).
