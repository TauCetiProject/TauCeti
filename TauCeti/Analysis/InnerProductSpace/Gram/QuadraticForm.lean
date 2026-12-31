/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
import TauCeti.Data.Matrix.DotProduct

/-!
# Quadratic forms evaluated on Gram matrices

Let `N` be a real square matrix, indexed by a finite type, whose quadratic form is nonnegative:
`0 ≤ ξ ⬝ᵥ (N *ᵥ ξ)` for every real vector `ξ`. The matrix `N` need not be symmetric. Then for
every family `u` in a real inner product space,

  `0 ≤ ∑ i, ∑ j, N i j * ⟪u i, u j⟫_ℝ`

(`Matrix.sum_mul_real_inner_nonneg`): the quadratic form stays nonnegative when the products
`ξ i * ξ j` of real numbers are replaced by the inner products of vectors. The symmetric part
`N + Nᵀ` is positive semidefinite, so is the Gram matrix of `u`, hence so is their entrywise
product by the Schur product theorem (`Matrix.PosSemidef.hadamard`), and the sum of the entries
of a positive semidefinite matrix is nonnegative. For a positive semidefinite `N` the statement is
also `Matrix.hadamardPairing_nonneg` for the Gram matrix of `u` with weight `1`; the point here
is that a nonnegative quadratic form suffices, without symmetry.

This is how a scalar stability inequality for a numerical method, such as the positive
semidefiniteness of the algebraic stability matrix of a Runge–Kutta method, passes to the
differences of solutions in an inner product space.

For a matrix `R` over an `RCLike` field `𝕜` and vectors of a Euclidean space, the weighted sum
`∑ a, ∑ b, R a b * ⟪c a, d b⟫_𝕜` is the sum over the coordinates of the values of the sesquilinear
form of `R` (`Matrix.sum_mul_inner_eq_sum_dotProduct_mulVec`). For positive semidefinite `R` and a
family `c` in any inner product space over `𝕜`, the sum `∑ a, ∑ b, R a b * ⟪c a, c b⟫_𝕜` is
nonnegative by `Matrix.PosSemidef.sum_sum_mul_nonneg` applied to `Matrix.posSemidef_gram`.

## Provenance

`Matrix.sum_mul_inner_eq_sum_dotProduct_mulVec` is adapted from
`New.Floors.PlaceData.headSumNormSq_eq_sum` in `grh/src/New/Spanning/Frames/TopFloor.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) at revision `72fead1`
(Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open scoped InnerProductSpace Matrix

namespace Matrix

variable {n F : Type*} [Fintype n] [SeminormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Transposing a real matrix does not change its form on a family of vectors of a real inner
product space: `∑ i, ∑ j, Nᵀ i j * ⟪u i, u j⟫_ℝ = ∑ i, ∑ j, N i j * ⟪u i, u j⟫_ℝ`, by symmetry of
the inner product. -/
theorem sum_sum_transpose_mul_real_inner (N : Matrix n n ℝ) (u : n → F) :
    ∑ i, ∑ j, Nᵀ i j * ⟪u i, u j⟫_ℝ = ∑ i, ∑ j, N i j * ⟪u i, u j⟫_ℝ := by
  rw [Finset.sum_comm]
  simp_rw [transpose_apply, real_inner_comm (u _) (u _)]

/-- A real matrix whose quadratic form is nonnegative on real vectors gives a nonnegative form on
every family of vectors of a real inner product space: `0 ≤ ∑ i, ∑ j, N i j * ⟪u i, u j⟫_ℝ`.
The matrix need not be symmetric. -/
theorem sum_mul_real_inner_nonneg {N : Matrix n n ℝ} (hN : ∀ ξ : n → ℝ, 0 ≤ ξ ⬝ᵥ (N *ᵥ ξ))
    (u : n → F) : 0 ≤ ∑ i, ∑ j, N i j * ⟪u i, u j⟫_ℝ := by
  classical
  have hS : (N + Nᵀ).PosSemidef := by
    refine .of_dotProduct_mulVec_nonneg ?_ fun ξ ↦ ?_
    · simpa [conjTranspose_eq_transpose_of_trivial] using isHermitian_add_transpose_self N
    · rw [star_trivial, add_mulVec, dotProduct_add, dotProduct_transpose_mulVec]
      linarith [hN ξ]
  have h := (hS.hadamard (posSemidef_gram ℝ u)).dotProduct_mulVec_nonneg 1
  simp only [star_trivial, dotProduct, mulVec, hadamard_apply, gram_apply, Matrix.add_apply,
    Pi.one_apply, one_mul, mul_one, add_mul, Finset.sum_add_distrib] at h
  linarith [sum_sum_transpose_mul_real_inner N u]

/-- The sum of the inner products `⟪c a, d b⟫_𝕜` of vectors of `EuclideanSpace 𝕜 α`, weighted by the
entries `R a b` of a matrix, splits over the coordinates `x : α` as the sum of the values
`star (c a x)ₐ ⬝ᵥ R *ᵥ (d b x)_b`. -/
theorem sum_mul_inner_eq_sum_dotProduct_mulVec {m n α 𝕜 : Type*} [Fintype m] [Fintype n]
    [Fintype α] [RCLike 𝕜] (R : Matrix m n 𝕜) (c : m → EuclideanSpace 𝕜 α)
    (d : n → EuclideanSpace 𝕜 α) :
    ∑ a, ∑ b, R a b * ⟪c a, d b⟫_𝕜 =
      ∑ x, star (fun a ↦ c a x) ⬝ᵥ R *ᵥ fun b ↦ d b x := by
  simpa [PiLp.inner_apply, dotProduct, mul_comm] using
    R.sum_mul_dotProduct_eq_sum_dotProduct_mulVec (fun a x ↦ star (c a x)) fun b x ↦ d b x

end Matrix
