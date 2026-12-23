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
most `d` (`Matrix.rank_gram_le`), and an entrywise square of a matrix of rank `r` has rank at most
`r (r + 1) / 2` (`Matrix.two_mul_rank_hadamard_self_le`). Over `ℂ` its image in `ℂ`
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

variable [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {x : ι → E}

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
    exact linearIndependent_row_iff_isUnit.1 (by rwa [row_of])
  have hd : (gram ℝ x).rank ≤ finrank ℝ E :=
    (rank_gram_le (𝕜 := ℝ) x).trans (Submodule.finrank_le _)
  have h := two_mul_rank_hadamard_self_le (gram ℝ x)
  rw [rank_of_isUnit _ hu] at h
  exact h.trans (Nat.mul_le_mul hd (Nat.add_le_add_right hd 1))

end Real

section Complex

variable [SeminormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {x : ι → E}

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
  have hG : (gram ℂ x).rank ≤ finrank ℂ E :=
    (rank_gram_le (𝕜 := ℂ) x).trans (Submodule.finrank_le _)
  have hN : IsUnit N := linearIndependent_row_iff_isUnit.1 (by simpa only [N, row_of] using hx)
  calc Fintype.card ι = N.rank := (rank_of_isUnit N hN).symm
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
