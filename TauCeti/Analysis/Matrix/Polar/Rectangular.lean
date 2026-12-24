/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Order
public import TauCeti.Analysis.InnerProductSpace.Polar.Finite
public import TauCeti.Analysis.Matrix.FunctionalCalculus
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

The polar factor can be read off a compact singular value decomposition. If `U` and `V` have
orthonormal columns (`Uᴴ U = 1` and `Vᴴ V = 1`), then multiplying by `U` on the left and by `Vᴴ` on
the right transforms it in the same way: for any rectangular `S`, the polar factor of `U S Vᴴ` is
`U` times the polar factor of `S` times `Vᴴ`
(`Matrix.polarFactor_mul_mul_conjTranspose`). A positive definite matrix has polar factor `1`
(`Matrix.PosDef.polarFactor_eq_one`). Hence if `A = U Σ Vᴴ` with `Σ` diagonal with positive
entries, then the polar factor of `A` is `U Vᴴ`
(`Matrix.polarFactor_mul_diagonal_mul_conjTranspose`).

Functions of the Gram matrix `Aᴴ * A` are functions of the modulus of the Euclidean linear map:
`Matrix.toEuclideanLin_cfc_conjTranspose_mul_self` identifies `cfc f (Aᴴ * A)` with
`s ↦ f (s²)` applied to `|A|`, and `Matrix.toEuclideanLin_cfc_comp_sqrt_conjTranspose_mul_self`
identifies `cfc (fun t ↦ g √t) (Aᴴ * A)` with `g` applied to `|A|`. This is how statements about
the modulus, such as the spectral form of the Newton–Schulz iterations, are read in matrix
coordinates.

## References

* R. A. Horn and C. R. Johnson, *Matrix Analysis*, second edition, Cambridge University Press,
  2013, Section 7.3.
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

/-- A function of the Gram matrix `Aᴴ * A` acts as the function `s ↦ f (s²)` of the modulus of
the Euclidean linear map of `A`. -/
theorem toEuclideanLin_cfc_conjTranspose_mul_self (A : Matrix m n 𝕜) (f : ℝ → ℝ) :
    toEuclideanLin (cfc f (Aᴴ * A)) =
      (toEuclideanLin A).isSymmetric_operatorAbs.cfc (fun s ↦ f (s ^ 2)) := by
  simp only [(isHermitian_conjTranspose_mul_self A).toEuclideanLin_cfc,
    toEuclideanLin_conjTranspose_mul, LinearMap.cfc_adjoint_comp_self_eq_cfc_operatorAbs]

/-- The function `t ↦ g (√t)` of the Gram matrix `Aᴴ * A` acts as the function `g` of the modulus
of the Euclidean linear map of `A`. -/
theorem toEuclideanLin_cfc_comp_sqrt_conjTranspose_mul_self (A : Matrix m n 𝕜) (g : ℝ → ℝ) :
    toEuclideanLin (cfc (fun t ↦ g √t) (Aᴴ * A)) =
      (toEuclideanLin A).isSymmetric_operatorAbs.cfc g := by
  rw [toEuclideanLin_cfc_conjTranspose_mul_self]
  -- The modulus has the nonnegative singular values as eigenvalues, where `√(s²) = s`.
  refine LinearMap.IsSymmetric.cfc_congr _ fun μ hμ ↦ ?_
  obtain ⟨j, rfl⟩ := (toEuclideanLin A).exists_singularValues_eq_of_hasEigenvalue_operatorAbs hμ
  rw [Real.sqrt_sq (LinearMap.singularValues_nonneg _ _)]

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

section CompactSVD

open scoped ComplexOrder

variable {r : Type*} [Fintype r] [DecidableEq r]

/-- If `U` and `V` have orthonormal columns, then multiplying by `U` on the left and by `Vᴴ` on the
right transforms the canonical polar factor in the same way: the polar factor of `U S Vᴴ` is
`U U_S Vᴴ`, where `U_S` is the polar factor of `S`. The middle factor `S` may be rectangular. -/
theorem polarFactor_mul_mul_conjTranspose {s : Type*} [Fintype s] [DecidableEq s]
    {U : Matrix m r 𝕜} {V : Matrix n s 𝕜} (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (S : Matrix r s 𝕜) : (U * S * Vᴴ).polarFactor = U * S.polarFactor * Vᴴ := by
  apply toEuclideanLin.injective
  simp only [toEuclideanLin_polarFactor, toEuclideanLin_mul_conjTranspose]
  simp only [toLpLin_mul_same, toEuclideanLin_polarFactor,
    ← toEuclideanLinearIsometry_toLinearMap hU, ← toEuclideanLinearIsometry_toLinearMap hV,
    LinearMap.polarFactor_comp_adjoint_linearIsometry, LinearMap.polarFactor_linearIsometry_comp]

/-- The canonical polar factor of a positive definite matrix is the identity. -/
theorem PosDef.polarFactor_eq_one {S : Matrix r r 𝕜} (hS : S.PosDef) : S.polarFactor = 1 := by
  apply toEuclideanLin.injective
  rw [toEuclideanLin_polarFactor, (isPositive_toEuclideanLin_iff.2 hS.posSemidef).polarFactor_eq_id
    ((injective_toEuclideanLin_iff S).2 (mulVec_injective_iff_isUnit.2 hS.isUnit)), toLpLin_one]

/-- **The polar factor in compact singular value decomposition form.** If `A = U Σ Vᴴ`, where `U`
and `V` have orthonormal columns and `Σ` is a diagonal matrix with positive diagonal entries, then
the canonical polar factor of `A` is `U Vᴴ`. The diagonal entries need not be sorted. When `A` has
full column rank and `V` is square, this is the factor `U Vᴴ` of a thin singular value
decomposition. -/
theorem polarFactor_mul_diagonal_mul_conjTranspose {U : Matrix m r 𝕜} {V : Matrix n r 𝕜}
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) {σ : r → ℝ} (hσ : ∀ i, 0 < σ i) :
    (U * diagonal (fun i ↦ (σ i : 𝕜)) * Vᴴ).polarFactor = U * Vᴴ := by
  rw [polarFactor_mul_mul_conjTranspose hU hV,
    (posDef_diagonal_iff.2 fun i ↦ RCLike.ofReal_pos.2 (hσ i)).polarFactor_eq_one, Matrix.mul_one]

end CompactSVD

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
