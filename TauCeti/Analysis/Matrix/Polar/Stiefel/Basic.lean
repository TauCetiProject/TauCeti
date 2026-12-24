/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Polar.Rectangular
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Gram
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung
import TauCeti.Analysis.Real.Sqrt
import TauCeti.LinearAlgebra.Matrix.Gram.Stiefel

/-!
# The polar factor of a Stiefel tangent step

Let `X` be a real matrix with orthonormal columns and let `Z` satisfy
`Xᵀ * Z + Zᵀ * X = 0`. The step `X + Z` has full column rank, so its canonical polar
factor `R` has orthonormal columns. The identity `Rᵀ * R = 1` allows another tangent
step at `R`. Norm preservation is useful for estimating the distance between the
step and its polar retraction. The ordered singular values of `X + Z` are
`√(1 + σᵢ(Z)²)`, all at least one up to the column dimension and at most
`√(1 + ‖Z‖_op²)`. The square root of
`1 + Zᵀ * Z` takes `R` back to `X + Z` by right multiplication, and its inverse
gives the retraction explicitly.

## References

* N. Boumal, *An Introduction to Optimization on Smooth Manifolds*, §7.3, equations
  (7.23) and (7.24).
-/

public section

namespace Matrix

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (X : Matrix m n ℝ) {Z : Matrix m n ℝ}

/-- If `X` has orthonormal columns and `Z` is tangent at `X`, the polar factor of
`X + Z` also has orthonormal columns. -/
theorem transpose_polarFactor_add_mul_self_eq_one_of_tangent
    (hX : Xᵀ * X = 1) (hZ : Xᵀ * Z + Zᵀ * X = 0) :
    (X + Z).polarFactorᵀ * (X + Z).polarFactor = 1 := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (X + Z).conjTranspose_polarFactor_mul_self_eq_one_of_mulVec_injective
      (X.add_mulVec_injective_of_tangent hX hZ)

/-- If `X` has orthonormal columns and `Z` is tangent at `X`, the polar factor of
`X + Z` preserves the Euclidean norm. -/
theorem norm_toEuclideanLin_polarFactor_add_apply_of_tangent
    (hX : Xᵀ * X = 1) (hZ : Xᵀ * Z + Zᵀ * X = 0) (v : EuclideanSpace ℝ n) :
    ‖toEuclideanLin (X + Z).polarFactor v‖ = ‖v‖ :=
  (X + Z).norm_toEuclideanLin_polarFactor_apply_of_mulVec_injective
    (X.add_mulVec_injective_of_tangent hX hZ) v

/-- The singular values of a Stiefel tangent step in decreasing order, including
those corresponding to zero singular values of `Z`. -/
theorem singularValues_toEuclideanLin_add_of_tangent
    (hX : Xᵀ * X = 1) (hZ : Xᵀ * Z + Zᵀ * X = 0) {i : ℕ} (hi : i < Fintype.card n) :
    (toEuclideanLin (X + Z)).singularValues i = √(1 + (toEuclideanLin Z).singularValues i ^ 2) := by
  have hGram : (X + Z)ᴴ * (X + Z) = Zᴴ * Z + (1 : ℝ) • (1 : Matrix n n ℝ) := by
    rw [conjTranspose_eq_transpose_of_trivial, conjTranspose_eq_transpose_of_trivial,
      X.transpose_add_mul_self_of_tangent hX hZ, one_smul, add_comm]
  have hA := isHermitian_conjTranspose_mul_self (X + Z)
  have hB := isHermitian_conjTranspose_mul_self Z
  have hshift := hA.eigenvalues₀_congr hGram (hGram ▸ hA)
  rw [hB.eigenvalues₀_add_smul_one] at hshift
  symm
  apply (Real.sqrt_eq_iff_eq_sq (by positivity) (LinearMap.singularValues_nonneg _ _)).2
  simpa only [Pi.add_apply, eigenvalues₀_conjTranspose_mul_self_eq_sq_singularValues,
    add_comm] using (congrFun hshift ⟨i, hi⟩).symm

/-- Every singular value of a Stiefel tangent step below the column dimension is
at least one, regardless of the size of the step. -/
theorem one_le_singularValues_toEuclideanLin_add_of_tangent
    (hX : Xᵀ * X = 1) (hZ : Xᵀ * Z + Zᵀ * X = 0) {i : ℕ} (hi : i < Fintype.card n) :
    1 ≤ (toEuclideanLin (X + Z)).singularValues i := by
  rw [X.singularValues_toEuclideanLin_add_of_tangent hX hZ hi]
  exact Real.one_le_sqrt_one_add_sq _

/-- Every singular value of a Stiefel tangent step is at most `√(1 + ‖Z‖_op²)`, where
`‖Z‖_op` is the operator norm of `Z`. -/
theorem singularValues_toEuclideanLin_add_le_of_tangent
    (hX : Xᵀ * X = 1) (hZ : Xᵀ * Z + Zᵀ * X = 0) (i : ℕ) :
    (toEuclideanLin (X + Z)).singularValues i ≤
      √(1 + ‖(toEuclideanLin Z).toContinuousLinearMap‖ ^ 2) := by
  by_cases hi : i < Fintype.card n
  · rw [X.singularValues_toEuclideanLin_add_of_tangent hX hZ hi,
      LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero]
    gcongr
    · exact (toEuclideanLin Z).singularValues_nonneg i
    · exact (toEuclideanLin Z).singularValues_antitone (Nat.zero_le i)
  · rw [LinearMap.singularValues_of_finrank_le _ (by simpa using hi)]
    positivity

open scoped MatrixOrder

/-- Right multiplication by the positive square root of `1 + Zᵀ * Z` recovers the
straight step from the polar retraction. -/
theorem polarFactor_add_mul_sqrt_of_tangent
    (hX : Xᵀ * X = 1) (hZ : Xᵀ * Z + Zᵀ * X = 0) :
    (X + Z).polarFactor * CFC.sqrt (1 + Zᵀ * Z) = X + Z := by
  simpa only [conjTranspose_eq_transpose_of_trivial, X.transpose_add_mul_self_of_tangent hX hZ]
    using (X + Z).polarFactor_mul_sqrt_conjTranspose_mul_self

/-- The polar retraction of a Stiefel tangent step is the straight step times the
inverse square root of `1 + Zᵀ * Z` (Boumal, §7.3, (7.24)). -/
theorem polarFactor_add_eq_mul_inv_sqrt_of_tangent
    (hX : Xᵀ * X = 1) (hZ : Xᵀ * Z + Zᵀ * X = 0) :
    (X + Z).polarFactor = (X + Z) * (CFC.sqrt (1 + Zᵀ * Z))⁻¹ := by
  simpa only [conjTranspose_eq_transpose_of_trivial, X.transpose_add_mul_self_of_tangent hX hZ]
    using (X + Z).polarFactor_eq_mul_inv_sqrt_of_mulVec_injective
      (X.add_mulVec_injective_of_tangent hX hZ)

end Matrix
