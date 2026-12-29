/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.SingularValues.Least
public import TauCeti.Analysis.Matrix.RestrictedIsometry
import TauCeti.Analysis.Matrix.EuclideanLin.Transpose
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Gram deviations from extreme singular values

The deviation `‖Bᴴ B - 1‖` of the Gram matrix of a matrix `B` from the identity is controlled by
the largest and the smallest singular value of `B`: every eigenvalue of `Bᴴ B` lies between
`σ_min(B)²` and `σ_max(B)²`, so

`‖Bᴴ B - 1‖ ≤ max (σ_max(B)² - 1) (1 - σ_min(B)²)`.

Applied to the column submatrices `A_S` of a real matrix `A`, this bounds the Gram deviations
`‖A_Sᵀ A_S - 1‖`, and so the restricted isometry constants, by tail bounds for the extreme
singular values of the submatrices.

## Main results

* `Matrix.l2_opNorm_conjTranspose_mul_self_sub_one_le_max`: the bound of `‖Bᴴ B - 1‖` by the
  extreme singular values of `B`.
* `Matrix.restrictedGramDeviation_le_max`: the bound of the Gram deviation of the columns in `S`
  by the extreme singular values of the column submatrix.

## References

* S. Foucart and H. Rauhut, *A Mathematical Introduction to Compressive Sensing*, Birkhäuser,
  2013, proof of Thm 9.27 (p. 292).
-/

public section

open scoped Matrix.Norms.L2Operator

namespace Matrix

/-- The Gram matrix `Bᴴ B` is within `max (σ_max(B)² - 1) (1 - σ_min(B)²)` of the identity in the
Euclidean operator norm, where `σ_max` is the singular value of index `0` and `σ_min` the minimal
stretch of `B`. -/
theorem l2_opNorm_conjTranspose_mul_self_sub_one_le_max {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m]
    [Fintype n] [DecidableEq n] (B : Matrix m n 𝕜) :
    ‖Bᴴ * B - 1‖ ≤ max ((toEuclideanLin B).singularValues 0 ^ 2 - 1)
      (1 - (toEuclideanLin B).minimalStretch ^ 2) := by
  set σ := (toEuclideanLin B).singularValues 0
  set ℓ := (toEuclideanLin B).minimalStretch
  have hherm : (Bᴴ * B - 1).IsHermitian :=
    (isHermitian_conjTranspose_mul_self B).sub isHermitian_one
  have hℓ0 : 0 ≤ ℓ := (toEuclideanLin B).minimalStretch_nonneg
  have hℓσ : ℓ ≤ σ := by
    rw [show ℓ = _ from LinearMap.minimalStretch_def _]
    exact (toEuclideanLin B).singularValues_antitone (Nat.zero_le _)
  refine hherm.l2_opNorm_le_of_forall_abs_re_inner_le ?_ fun z ↦ ?_
  · -- One of the two terms is nonnegative, according as `σ_max ≥ 1` or not.
    rcases le_or_gt 1 σ with h | h
    · exact le_max_of_le_left (by nlinarith)
    · exact le_max_of_le_right (by nlinarith)
  -- `σ_min ‖z‖ ≤ ‖B z‖ ≤ σ_max ‖z‖`.
  have hup : ‖toEuclideanLin B z‖ ≤ σ * ‖z‖ := by
    simpa [σ, LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero] using
      (LinearMap.toContinuousLinearMap (toEuclideanLin B)).le_opNorm z
  have hlo : ℓ * ‖z‖ ≤ ‖toEuclideanLin B z‖ :=
    (toEuclideanLin B).minimalStretch_mul_norm_le_norm_apply z
  have hz := norm_nonneg z
  rw [← norm_toEuclideanLin_sq_sub_norm_sq, abs_le]
  constructor
  · nlinarith [le_max_right (σ ^ 2 - 1) (1 - ℓ ^ 2), mul_nonneg hℓ0 hz,
      mul_le_mul hlo hlo (mul_nonneg hℓ0 hz) (norm_nonneg _), sq_nonneg ‖z‖]
  · nlinarith [le_max_left (σ ^ 2 - 1) (1 - ℓ ^ 2), mul_nonneg hℓ0 hz,
      mul_le_mul hup hup (norm_nonneg _) (mul_nonneg (hℓ0.trans hℓσ) hz), sq_nonneg ‖z‖]

/-- The Gram deviation `‖A_Sᵀ A_S - 1‖` of the columns of `A` in `S` is at most the larger of
`σ_max(A_S)² - 1` and `1 - σ_min(A_S)²`, where `σ_max` is the singular value of index `0` and
`σ_min` the minimal stretch of the column submatrix `A_S`. -/
theorem restrictedGramDeviation_le_max {m ι : Type*} [Fintype m] [DecidableEq ι]
    (A : Matrix m ι ℝ) (S : Finset ι) :
    (A.restrictedGramDeviation S : ℝ) ≤
      max ((toEuclideanLin (A.submatrix id (Subtype.val : S → ι))).singularValues 0 ^ 2 - 1)
        (1 - (toEuclideanLin (A.submatrix id (Subtype.val : S → ι))).minimalStretch ^ 2) := by
  rw [coe_restrictedGramDeviation, ← conjTranspose_eq_transpose_of_trivial]
  exact l2_opNorm_conjTranspose_mul_self_sub_one_le_max _

end Matrix
