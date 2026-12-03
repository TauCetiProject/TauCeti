/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.Matrix.Order

/-!
# Nonnegative quadratic forms evaluated on Gram matrices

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
    · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_add, transpose_transpose,
        add_comm]
    · rw [star_trivial, add_mulVec, dotProduct_add, mulVec_transpose, dotProduct_comm ξ (ξ ᵥ* N),
        ← dotProduct_mulVec]
      linarith [hN ξ]
  have h := (hS.hadamard (posSemidef_gram ℝ u)).dotProduct_mulVec_nonneg 1
  simp only [star_trivial, dotProduct, mulVec, hadamard_apply, gram_apply, Matrix.add_apply,
    Pi.one_apply, one_mul, mul_one, add_mul, Finset.sum_add_distrib] at h
  linarith [sum_sum_transpose_mul_real_inner N u]

end Matrix
