/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.Diagram
import Mathlib.Algebra.BigOperators.Fin
import TauCeti.Data.Nat.Choose.Basic

/-!
# Stanley's row-index sum `n(λ)`

This file defines Stanley's row-index sum `YoungDiagram.rowIndexSum μ = ∑ c ∈ μ.cells, c.1` for a
Young diagram `μ` (with `0`-indexed rows and columns) and records its two standard readings and the
column-squares identity:

* `YoungDiagram.rowIndexSum_eq_sum_rowLen`: summing by rows gives
  `μ.rowIndexSum = ∑ i ∈ range (μ.colLen 0), i * μ.rowLen i`.
* `YoungDiagram.rowIndexSum_eq_sum_choose`: summing by columns gives **Stanley's Proposition
  1.8.3**, `μ.rowIndexSum = ∑ j ∈ range (μ.rowLen 0), (μ.colLen j).choose 2`.
* `YoungDiagram.sum_sq_colLen`: combining with `m ^ 2 = m + 2 * m.choose 2` gives
  `∑ j ∈ range (μ.rowLen 0), μ.colLen j ^ 2 = μ.card + 2 * μ.rowIndexSum`.

## Main definitions

* `YoungDiagram.rowIndexSum`: Stanley's `n(λ) = ∑ c ∈ μ.cells, c.1`.

## Main results

* `YoungDiagram.rowIndexSum_eq_sum_rowLen`: row-length formula for `n(λ)`.
* `YoungDiagram.rowIndexSum_eq_sum_choose`: Stanley's Proposition 1.8.3.
* `YoungDiagram.sum_sq_colLen`: column-squares identity `∑_j (λ'_j)² = |λ| + 2 n(λ)`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, second edition, Cambridge University Press,
  2012, Section 1.8, Proposition 1.8.3, p. 69.
* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, second edition, Oxford University
  Press, 1995, Chapter I, Section 1, (1.5)–(1.6).
-/

public section

open Finset

namespace YoungDiagram

/-- Stanley's `n(λ)`: the sum of the `0`-indexed row coordinates of the cells of `μ`. -/
def rowIndexSum (μ : YoungDiagram) : ℕ :=
  ∑ c ∈ μ.cells, c.1

/-- The defining formula of `YoungDiagram.rowIndexSum`. -/
theorem rowIndexSum_def (μ : YoungDiagram) : μ.rowIndexSum = ∑ c ∈ μ.cells, c.1 :=
  (rfl)

/-- The empty Young diagram has row-index sum `0`. -/
@[simp]
theorem rowIndexSum_bot : (⊥ : YoungDiagram).rowIndexSum = 0 := by
  simp [rowIndexSum_def]

/-- `n(λ) = ∑_{i < λ'_0} i * λ_i`, summing over rows (counted from `0`). -/
theorem rowIndexSum_eq_sum_rowLen (μ : YoungDiagram) :
    μ.rowIndexSum = ∑ i ∈ range (μ.colLen 0), i * μ.rowLen i :=
  μ.sum_cells_fst_eq_sum_range le_rfl

/-- **Stanley's Proposition 1.8.3**: `n(λ) = ∑_{j < λ_0} C(λ'_j, 2)`. -/
theorem rowIndexSum_eq_sum_choose (μ : YoungDiagram) :
    μ.rowIndexSum = ∑ j ∈ range (μ.rowLen 0), (μ.colLen j).choose 2 := by
  simpa [rowIndexSum_def] using
    μ.transpose.sum_cells_snd_eq_sum_range (N := μ.rowLen 0) (by simp)

/-- Column-squares identity: `∑_{j < λ_0} (λ'_j)² = |λ| + 2 n(λ)`. -/
theorem sum_sq_colLen (μ : YoungDiagram) :
    ∑ j ∈ range (μ.rowLen 0), μ.colLen j ^ 2 = μ.card + 2 * μ.rowIndexSum := by
  have hcard : μ.card = ∑ j ∈ range (μ.rowLen 0), μ.colLen j := by
    rw [← μ.sum_colLen_eq_card le_rfl, Fin.sum_univ_eq_sum_range]
  rw [rowIndexSum_eq_sum_choose, hcard, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun j _ ↦ Nat.sq_eq_add_two_mul_choose_two (μ.colLen j)

end YoungDiagram
