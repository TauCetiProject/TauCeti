/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.Partitions.JackContentSum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NoncommRing
import TauCeti.Data.Nat.Choose.Basic

/-!
# Upper bounds for the content sum of a Young diagram

The `α`-content of the cell in row `i` and column `j` of a Young diagram, both numbered from `0`, is
`α j - i`, where `α` is an element of a ring; for `α = 1` it is the content of the cell. For a
diagram `μ` with `n` cells and row lengths `μᵢ`, the sum `C(μ)` of the `α`-contents of the cells
(`YoungDiagram.jackContentSum`) satisfies `α n + 2 C(μ) = α ∑ᵢ μᵢ² - 2 ∑ᵢ i μᵢ`. For `α ≥ 0` in an
ordered ring we deduce two upper bounds in terms of the length `a` of the first row and the number
`b = n - a` of cells below it:

* `α n + 2 C(μ) ≤ α a n`, which is the sharper one for `α = 1` when the first row is short, and
* `α n + 2 C(μ) ≤ α (a² + b²) - 2 b`, which is the sharper one when the first row is long.

For `α = 1`, up to normalization, `C(μ)` is the value at a transposition of the irreducible
character of the symmetric group attached to `μ`, so these are bounds for character ratios. For
general `α` it is, up to a constant, an eigenvalue of the Laplace–Beltrami operator on Jack
polynomials.

## Main statements

* `YoungDiagram.mul_card_add_two_mul_jackContentSum_eq`: the `α`-content sum in terms of the squares
  of the row lengths.
* `YoungDiagram.mul_card_add_two_mul_jackContentSum_le_mul_rowLen_zero_mul_card` and
  `YoungDiagram.mul_card_add_two_mul_jackContentSum_le_mul_sq_add_sq_sub`: the two upper bounds.

## References

* P. Diaconis and M. Shahshahani, *Generating a random permutation with random transpositions*,
  Z. Wahrsch. Verw. Gebiete 57 (1981), 159–179, for `α = 1`.
-/

public section

open Finset

namespace YoungDiagram

variable {R : Type*} [Ring R]

/-- **The `α`-content sum in terms of the squares of the row lengths.** For a diagram with `n` cells
and row lengths `μᵢ`, the rows numbered from `0`, `α n` plus twice the `α`-content sum is
`α ∑ᵢ μᵢ² - 2 ∑ᵢ i μᵢ`. The range of rows is any range containing all of them. -/
theorem mul_card_add_two_mul_jackContentSum_eq (μ : YoungDiagram) (α : R) {N : ℕ}
    (hN : μ.colLen 0 ≤ N) :
    α * μ.card + 2 * μ.jackContentSum α =
      α * (∑ i ∈ range N, μ.rowLen i ^ 2 : ℕ) - 2 * (∑ i ∈ range N, i * μ.rowLen i : ℕ) := by
  have hsq : ∑ i ∈ range N, μ.rowLen i ^ 2 = μ.card + 2 * ∑ c ∈ μ.cells, c.2 := by
    rw [μ.card_eq_sum_range_rowLen hN, μ.sum_cells_snd_eq_sum_range hN, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ ↦ Nat.sq_eq_add_two_mul_choose_two _
  rw [hsq, ← μ.sum_cells_fst_eq_sum_range hN, jackContentSum_eq_mul_sub, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat]
  noncomm_ring

variable [PartialOrder R] [IsOrderedRing R] {α : R}

/-- For `α ≥ 0`, `α` times the number of cells of a Young diagram plus twice its `α`-content sum is
at most `α` times the length of the first row times the number of cells. Equality holds for a
diagram with at most one row. -/
theorem mul_card_add_two_mul_jackContentSum_le_mul_rowLen_zero_mul_card (μ : YoungDiagram)
    (hα : 0 ≤ α) :
    α * μ.card + 2 * μ.jackContentSum α ≤ α * (μ.rowLen 0 * μ.card : ℕ) := by
  have hsq : ∑ i ∈ range (μ.colLen 0), μ.rowLen i ^ 2 ≤ μ.rowLen 0 * μ.card := by
    rw [μ.card_eq_sum_range_rowLen le_rfl, mul_sum]
    refine sum_le_sum fun i _ ↦ ?_
    rw [sq]
    exact Nat.mul_le_mul_right _ (μ.rowLen_anti 0 i i.zero_le)
  rw [μ.mul_card_add_two_mul_jackContentSum_eq α le_rfl]
  exact (sub_le_self _ (mul_nonneg zero_le_two (Nat.cast_nonneg _))).trans
    (mul_le_mul_of_nonneg_left (Nat.mono_cast hsq) hα)

/-- If a Young diagram has `a` cells in its first row and `b` cells below it, then for `α ≥ 0`, `α`
times its number of cells plus twice its `α`-content sum is at most `α (a² + b²) - 2 b`. Equality
holds for a diagram with at most two rows. -/
theorem mul_card_add_two_mul_jackContentSum_le_mul_sq_add_sq_sub (μ : YoungDiagram) (hα : 0 ≤ α) :
    α * μ.card + 2 * μ.jackContentSum α ≤
      α * (μ.rowLen 0 ^ 2 + (μ.dropRows 1).card ^ 2 : ℕ) - 2 * (μ.dropRows 1).card := by
  set N := μ.colLen 0
  have hN : μ.colLen 0 ≤ N + 1 := Nat.le_succ _
  have hcard : (μ.dropRows 1).card = ∑ i ∈ range N, μ.rowLen (i + 1) := by
    simp only [(μ.dropRows 1).card_eq_sum_range_rowLen (colLen_dropRows_le (Nat.le_add_left N 1)),
      rowLen_dropRows, Nat.add_comm 1]
  -- Each row below the first has index at least `1`, and `∑ bᵢ² ≤ (∑ bᵢ)²`.
  have hsq : ∑ i ∈ range N, μ.rowLen (i + 1) ^ 2 ≤ (μ.dropRows 1).card ^ 2 := by
    rw [hcard]
    exact sum_sq_le_sq_sum_of_nonneg fun i _ ↦ Nat.zero_le _
  have hrows : (μ.dropRows 1).card ≤ ∑ i ∈ range N, (i + 1) * μ.rowLen (i + 1) := by
    rw [hcard]
    exact sum_le_sum fun i _ ↦ Nat.le_mul_of_pos_left _ i.succ_pos
  rw [μ.mul_card_add_two_mul_jackContentSum_eq α hN, sum_range_succ',
    sum_range_succ' (fun i ↦ i * _), zero_mul, add_zero, add_comm (∑ i ∈ range N, _)]
  exact sub_le_sub (mul_le_mul_of_nonneg_left (Nat.mono_cast (Nat.add_le_add_left hsq _)) hα)
    (mul_le_mul_of_nonneg_left (Nat.mono_cast hrows) zero_le_two)

end YoungDiagram
