/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Polar.Finite
import TauCeti.Analysis.InnerProductSpace.Polar.Isometry
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# The canonical polar factor of a rectangular matrix

For a real or complex matrix `A`, `Matrix.polarFactor` represents the canonical
partial isometry `LinearMap.polarFactor` in Euclidean coordinates. It vanishes on the
kernel of `A` and preserves norms on the orthogonal complement of that kernel.

The simp lemma `Matrix.toEuclideanLin_polarFactor` lets one apply the polar
decomposition of linear maps directly to rectangular matrices of any rank.
For a matrix of full column rank, the polar factor `U` has orthonormal columns
(`Uᴴ * U = 1`) and preserves norms on the whole domain.

The polar factor can be read off a compact singular value decomposition. Multiplying by matrices
with orthonormal columns on both sides transforms it in the same way: the polar factor of
`U S Vᴴ` is `U` times the polar factor of `S` times `Vᴴ` when `Uᴴ U = 1` and `Vᴴ V = 1`
(`Matrix.polarFactor_mul_mul_conjTranspose`). A positive definite matrix has polar factor `1`
(`Matrix.PosDef.polarFactor_eq_one`). Hence if `A = U Σ Vᴴ` with `Σ` diagonal with positive
entries, then the polar factor of `A` is `U Vᴴ`
(`Matrix.polarFactor_mul_diagonal_mul_conjTranspose`).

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

/-- Multiplying by matrices with orthonormal columns on both sides, `U` on the left and `Vᴴ` on the
right, transforms the canonical polar factor in the same way: the polar factor of `U S Vᴴ` is
`U U_S Vᴴ`. -/
theorem polarFactor_mul_mul_conjTranspose {U : Matrix m r 𝕜} {V : Matrix n r 𝕜}
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (S : Matrix r r 𝕜) :
    (U * S * Vᴴ).polarFactor = U * S.polarFactor * Vᴴ := by
  apply toEuclideanLin.injective
  have hU' : (toEuclideanLinearIsometry hU).toLinearMap = toEuclideanLin U :=
    LinearMap.ext fun x ↦ by simp
  have hV' : (toEuclideanLinearIsometry hV).toLinearMap = toEuclideanLin V :=
    LinearMap.ext fun x ↦ by simp
  rw [toEuclideanLin_polarFactor, toEuclideanLin_mul_conjTranspose,
    toEuclideanLin_mul_conjTranspose, toLpLin_mul_same, toLpLin_mul_same, ← hU', ← hV',
    LinearMap.polarFactor_comp_adjoint_linearIsometry, LinearMap.polarFactor_linearIsometry_comp,
    toEuclideanLin_polarFactor]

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

end Matrix
