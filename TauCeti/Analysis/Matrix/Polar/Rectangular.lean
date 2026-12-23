/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Order
public import TauCeti.Analysis.InnerProductSpace.Polar.Finite
import TauCeti.Analysis.InnerProductSpace.Polar.Isometry
import TauCeti.Analysis.Matrix.Sqrt

/-!
# The canonical polar factor of a rectangular matrix

For a real or complex matrix `A`, `Matrix.polarFactor` represents the canonical
partial isometry `LinearMap.polarFactor` in Euclidean coordinates. It vanishes on the
kernel of `A` and preserves norms on the orthogonal complement of that kernel.

The simp lemma `Matrix.toEuclideanLin_polarFactor` lets one apply the polar
decomposition of linear maps directly to rectangular matrices of any rank.
The positive factor is the continuous-functional-calculus square root of the Gram
matrix: `U * √(Aᴴ * A) = A`. For a matrix of full column rank this gives a formula
for `U` by right multiplication by the inverse square root. In this case `U` has
orthonormal columns (`Uᴴ * U = 1`) and preserves norms on the whole domain.
-/

public section

namespace Matrix

variable {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- The canonical polar factor of `A`, acting by zero on the kernel of `A`. -/
noncomputable def polarFactor (A : Matrix m n 𝕜) : Matrix m n 𝕜 :=
  toEuclideanLin.symm (toEuclideanLin A).polarFactor

/-- The polar factor in matrix coordinates. -/
theorem polarFactor_def (A : Matrix m n 𝕜) :
    A.polarFactor = toEuclideanLin.symm (toEuclideanLin A).polarFactor :=
  (rfl)

/-- Taking the polar factor commutes with passing to the Euclidean linear map. -/
@[simp]
theorem toEuclideanLin_polarFactor (A : Matrix m n 𝕜) :
    toEuclideanLin A.polarFactor = (toEuclideanLin A).polarFactor := by
  rw [polarFactor_def, LinearEquiv.apply_symm_apply]

/-- The canonical polar factor of the zero matrix is zero. -/
@[simp]
theorem polarFactor_zero : (0 : Matrix m n 𝕜).polarFactor = 0 :=
  toEuclideanLin.injective <| by simp

/-- The polar factor of a matrix with full column rank has orthonormal columns. -/
theorem conjTranspose_polarFactor_mul_self_eq_one_of_mulVec_injective (A : Matrix m n 𝕜)
    (hA : Function.Injective A.mulVec) : A.polarFactorᴴ * A.polarFactor = 1 := by
  apply toEuclideanLin.injective
  rw [toEuclideanLin_conjTranspose_mul, toEuclideanLin_polarFactor,
    ← LinearMap.polarIsometry_toLinearMap _ ((injective_toEuclideanLin_iff A).2 hA),
    LinearIsometry.adjoint_comp_self', toLpLin_one]

/-- The polar factor of a matrix with full column rank preserves the Euclidean norm. -/
theorem norm_toEuclideanLin_polarFactor_apply_of_mulVec_injective (A : Matrix m n 𝕜)
    (hA : Function.Injective A.mulVec) (v : EuclideanSpace 𝕜 n) :
    ‖toEuclideanLin A.polarFactor v‖ = ‖v‖ := by
  rw [toLpLin_apply, norm_toLp_mulVec_of_conjTranspose_mul_self
    (A.conjTranspose_polarFactor_mul_self_eq_one_of_mulVec_injective hA), WithLp.toLp_ofLp]

open scoped MatrixOrder ComplexOrder

/-- The positive square root of the column Gram matrix represents the modulus of the
Euclidean linear map, including when `A` has a nontrivial kernel. -/
@[simp]
theorem toEuclideanLin_sqrt_conjTranspose_mul_self (A : Matrix m n 𝕜) :
    toEuclideanLin (CFC.sqrt (Aᴴ * A)) = (toEuclideanLin A).operatorAbs := by
  apply LinearMap.IsPositive.eq_operatorAbs
  · rw [isPositive_toEuclideanLin_iff, ← nonneg_iff_posSemidef]
    exact CFC.sqrt_nonneg _
  · rw [← toLpLin_mul_same, CFC.sqrt_mul_sqrt_self _ (posSemidef_conjTranspose_mul_self A).nonneg,
      toEuclideanLin_conjTranspose_mul]

/-- **Rectangular polar decomposition.** The polar factor times the positive square
root of the Gram matrix recovers the original matrix, without a rank assumption. -/
@[simp]
theorem polarFactor_mul_sqrt_conjTranspose_mul_self (A : Matrix m n 𝕜) :
    A.polarFactor * CFC.sqrt (Aᴴ * A) = A := by
  apply toEuclideanLin.injective
  rw [toLpLin_mul_same, toEuclideanLin_polarFactor, toEuclideanLin_sqrt_conjTranspose_mul_self,
    LinearMap.polarFactor_comp_operatorAbs]

/-- For full column rank, multiplying by the inverse square root of the Gram matrix
on the right gives the canonical polar factor. -/
theorem polarFactor_eq_mul_inv_sqrt_of_mulVec_injective (A : Matrix m n 𝕜)
    (hA : Function.Injective A.mulVec) : A.polarFactor = A * (CFC.sqrt (Aᴴ * A))⁻¹ := by
  have h := (PosDef.conjTranspose_mul_self A hA).isUnit_det_sqrt
  calc
    _ = A.polarFactor * CFC.sqrt (Aᴴ * A) * (CFC.sqrt (Aᴴ * A))⁻¹ :=
      (mul_nonsing_inv_cancel_right _ _ h).symm
    _ = _ := by rw [polarFactor_mul_sqrt_conjTranspose_mul_self]

end Matrix
