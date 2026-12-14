/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
import TauCeti.Analysis.InnerProductSpace.Gram.Rank
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.Rank.Hadamard

/-!
# Dimension bounds from the squared norms of inner products

For a finite family `x` of `n` vectors, consider the real matrix `(‖⟪x i, x j⟫‖ ^ 2)`. If its rows
are linearly independent, the family lives in a space of dimension `d` with `2 n ≤ d (d + 1)`
over `ℝ` and `n ≤ d ^ 2` over `ℂ`.

Over `ℝ` the matrix is the entrywise square `G ⊙ G` of the Gram matrix `G`, which has rank at
most `d` (`Matrix.rank_gram`), and an entrywise square of a matrix of rank at most `d` has rank at
most `d (d + 1) / 2` (`Matrix.card_le_choose_of_isUnit_hadamard_self`). Over `ℂ` its image in `ℂ`
is the entrywise product `G ⊙ conj G`, of rank at most `d ^ 2` (`Matrix.rank_hadamard_le`).

These are the linear-algebraic halves of the absolute bounds for equiangular lines.

## Main results

* `TauCeti.two_mul_card_le_of_linearIndependent_norm_inner_sq`: over `ℝ`, `2 n ≤ d (d + 1)`.
* `TauCeti.card_le_sq_of_linearIndependent_norm_inner_sq`: over `ℂ`, `n ≤ d ^ 2`.

## References

* A. E. Brouwer, W. H. Haemers, *Spectra of graphs*, Springer, 2012, Theorem 10.6.1 and
  Proposition 10.6.2.
-/

public section

open Matrix Module

open scoped InnerProductSpace

namespace TauCeti

variable {E ι : Type*} [Fintype ι]

section Real

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {x : ι → E}

/-- If the rows of the matrix `(‖⟪x i, x j⟫‖ ^ 2)` of a family of `n` vectors in a real inner
product space of dimension `d` are linearly independent, then `2 n ≤ d (d + 1)`. -/
theorem two_mul_card_le_of_linearIndependent_norm_inner_sq
    (hx : LinearIndependent ℝ fun i j => ‖⟪x i, x j⟫_ℝ‖ ^ 2) :
    2 * Fintype.card ι ≤ finrank ℝ E * (finrank ℝ E + 1) := by
  classical
  have hG : gram ℝ x ⊙ gram ℝ x = of fun i j => ‖⟪x i, x j⟫_ℝ‖ ^ 2 := by
    ext i j
    rw [hadamard_apply, gram_apply, of_apply, Real.norm_eq_abs, sq_abs, sq]
  have hu : IsUnit (gram ℝ x ⊙ gram ℝ x) := by
    rw [hG]
    exact linearIndependent_row_iff_isUnit.1 hx
  have h := card_le_choose_of_isUnit_hadamard_self hu
    ((rank_gram x).trans_le (Submodule.finrank_le _))
  calc 2 * Fintype.card ι ≤ 2 * (finrank ℝ E + 1).choose 2 := Nat.mul_le_mul_left 2 h
    _ = finrank ℝ E * (finrank ℝ E + 1) := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm (finrank ℝ E + 1)]
      exact Nat.mul_div_cancel' (Nat.even_mul_succ_self _).two_dvd

end Real

section Complex

variable [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {x : ι → E}

/-- If the rows of the real matrix `(‖⟪x i, x j⟫‖ ^ 2)` of a family of `n` vectors in a complex
inner product space of dimension `d` are linearly independent, then `n ≤ d ^ 2`. -/
theorem card_le_sq_of_linearIndependent_norm_inner_sq
    (hx : LinearIndependent ℝ fun i j => ‖⟪x i, x j⟫_ℂ‖ ^ 2) :
    Fintype.card ι ≤ finrank ℂ E ^ 2 := by
  classical
  set N : Matrix ι ι ℝ := of fun i j => ‖⟪x i, x j⟫_ℂ‖ ^ 2
  have hmap : N.map (algebraMap ℝ ℂ) = gram ℂ x ⊙ (gram ℂ x).map (starRingEnd ℂ) := by
    ext i j
    simp only [N, map_apply, of_apply, hadamard_apply, gram_apply, Complex.coe_algebraMap,
      Complex.ofReal_pow, Complex.mul_conj']
  have hG : (gram ℂ x).rank ≤ finrank ℂ E := (rank_gram x).trans_le (Submodule.finrank_le _)
  calc Fintype.card ι = N.rank := (rank_of_isUnit N (linearIndependent_row_iff_isUnit.1 hx)).symm
    _ = (N.map (algebraMap ℝ ℂ)).rank := (rank_map N _).symm
    _ ≤ (gram ℂ x).rank * ((gram ℂ x).map (starRingEnd ℂ)).rank := by
      rw [hmap]
      exact rank_hadamard_le _ _
    _ = (gram ℂ x).rank * (gram ℂ x).rank := by rw [rank_map]
    _ ≤ finrank ℂ E ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul hG hG

end Complex

end TauCeti
