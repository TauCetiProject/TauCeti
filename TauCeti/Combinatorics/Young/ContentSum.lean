/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.Diagram
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Upper bounds for the content sum of a Young diagram

The content of the cell in row `i` and column `j` of a Young diagram, both numbered from `0`, is
`j - i` (`YoungDiagram.cellContent`). For a diagram `μ` with `n` cells and row lengths `μᵢ`, the
sum `C(μ)` of the contents of the cells satisfies `n + 2 C(μ) = ∑ᵢ μᵢ (μᵢ - 2 i)`. We deduce two
upper bounds in terms of the length `a` of the first row and the number `n - a` of cells below it:

* `n + 2 C(μ) ≤ a n`, which is the sharper one when the first row is short, and
* `n + 2 C(μ) ≤ a² + (n - a)² - 2 (n - a)`, which is the sharper one when the first row is long.

Up to normalization `C(μ)` is the value at a transposition of the irreducible character of the
symmetric group attached to `μ`, so these are bounds for character ratios.

## Main statements

* `YoungDiagram.sum_cellContent_transpose`: transposing a diagram negates its content sum.
* `YoungDiagram.card_add_two_mul_sum_cellContent_eq_sum_range`: the content sum in terms of the row
  lengths.
* `YoungDiagram.card_add_two_mul_sum_cellContent_le_rowLen_zero_mul_card` and
  `YoungDiagram.card_add_two_mul_sum_cellContent_le_sq_add_sq`: the two upper bounds.

## References

* P. Diaconis and M. Shahshahani, *Generating a random permutation with random transpositions*,
  Z. Wahrsch. Verw. Gebiete 57 (1981), 159–179.
-/

public section

open Finset

namespace YoungDiagram

/-- Transposing a Young diagram negates the sum of the contents of its cells. -/
theorem sum_cellContent_transpose (μ : YoungDiagram) :
    ∑ c ∈ μ.transpose.cells, cellContent c = -∑ c ∈ μ.cells, cellContent c := by
  simp only [sum_cells_transpose, cellContent_swap, sum_neg_distrib]

/-- **The content sum in terms of the row lengths.** The number of cells plus twice the sum of
their contents is `∑ᵢ μᵢ (μᵢ - 2 i)`, where `μᵢ` is the length of row `i` and the rows are numbered
from `0`. The range of rows is any range containing all of them. -/
theorem card_add_two_mul_sum_cellContent_eq_sum_range (μ : YoungDiagram) {N : ℕ}
    (hN : μ.colLen 0 ≤ N) :
    (μ.card : ℤ) + 2 * ∑ c ∈ μ.cells, cellContent c =
      ∑ i ∈ range N, (μ.rowLen i : ℤ) * (μ.rowLen i - 2 * i) := by
  have hrow (m i : ℕ) : (m : ℤ) + 2 * ∑ j ∈ range m, ((j : ℤ) - i) = m * (m - 2 * i) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ]
      push_cast
      linear_combination ih
  rw [μ.card_eq_sum_range_rowLen hN, sum_cells_eq_sum_range μ hN, Nat.cast_sum, mul_sum,
    ← sum_add_distrib]
  exact sum_congr rfl fun i _ ↦ by simpa only [cellContent_mk] using hrow (μ.rowLen i) i

/-- The number of cells of a Young diagram plus twice the sum of their contents is at most the
length of the first row times the number of cells. Equality holds for a diagram with at most one
row. -/
theorem card_add_two_mul_sum_cellContent_le_rowLen_zero_mul_card (μ : YoungDiagram) :
    (μ.card : ℤ) + 2 * ∑ c ∈ μ.cells, cellContent c ≤ μ.rowLen 0 * μ.card := by
  rw [μ.card_add_two_mul_sum_cellContent_eq_sum_range le_rfl, μ.card_eq_sum_range_rowLen le_rfl,
    Nat.cast_sum, mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  have h : (μ.rowLen i : ℤ) ≤ μ.rowLen 0 := by exact_mod_cast μ.rowLen_anti 0 i i.zero_le
  rw [mul_comm (μ.rowLen 0 : ℤ)]
  exact mul_le_mul_of_nonneg_left (by omega) (by positivity)

/-- If a Young diagram has `a` cells in its first row and `b` cells below it, then its number of
cells plus twice the sum of their contents is at most `a² + b² - 2 b`. Equality holds for a diagram
with at most two rows. -/
theorem card_add_two_mul_sum_cellContent_le_sq_add_sq (μ : YoungDiagram) :
    (μ.card : ℤ) + 2 * ∑ c ∈ μ.cells, cellContent c ≤
      (μ.rowLen 0 : ℤ) ^ 2 + (μ.card - μ.rowLen 0) ^ 2 - 2 * (μ.card - μ.rowLen 0) := by
  set N := μ.colLen 0
  have hN : μ.colLen 0 ≤ N + 1 := Nat.le_succ _
  have hcard : (μ.card : ℤ) - μ.rowLen 0 = ∑ i ∈ range N, (μ.rowLen (i + 1) : ℤ) := by
    rw [μ.card_eq_sum_range_rowLen hN, sum_range_succ']
    push_cast
    ring
  -- Each row below the first has index at least `1`, and `∑ bᵢ² ≤ (∑ bᵢ)²`.
  have hsq := sum_sq_le_sq_sum_of_nonneg (s := range N) (f := fun i ↦ (μ.rowLen (i + 1) : ℤ))
    fun i _ ↦ by positivity
  have hrows : ∑ i ∈ range N, (μ.rowLen (i + 1) : ℤ) * (μ.rowLen (i + 1) - 2 * (i + 1 : ℕ)) ≤
      ∑ i ∈ range N, (μ.rowLen (i + 1) : ℤ) ^ 2 - 2 * ∑ i ∈ range N, (μ.rowLen (i + 1) : ℤ) := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun i _ ↦ ?_
    have : (0 : ℤ) ≤ (μ.rowLen (i + 1) : ℤ) * i := by positivity
    push_cast
    linarith
  rw [μ.card_add_two_mul_sum_cellContent_eq_sum_range hN, sum_range_succ', hcard]
  push_cast at hrows ⊢
  linarith

end YoungDiagram
