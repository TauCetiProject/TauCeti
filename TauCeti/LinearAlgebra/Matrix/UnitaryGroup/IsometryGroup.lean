/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Form
public import TauCeti.LinearAlgebra.SesquilinearForm.IsometryGroup

/-!
# Unitary groups of matrices as isometry groups

For a square matrix `J` over a commutative ring with involution, `Matrix.sesqForm J` is the
sesquilinear form `(x, y) ↦ star x ⬝ᵥ J *ᵥ y`, semilinear in `x` for `starRingAut`. An element of
`Matrix.unitaryGroupOf J` is an isometry of this form (`Matrix.isometryOfMemUnitaryGroupOf`), and
the form of an invertible matrix is left-separating (`Matrix.separatingLeft_sesqForm`). So the
results on isometry groups of sesquilinear forms, such as those of
`TauCeti.LinearAlgebra.SesquilinearForm.Link`, apply to the unitary group of a Gram matrix.

## Main definitions and results

* `Matrix.sesqForm`: the sesquilinear form of a matrix.
* `Matrix.separatingLeft_sesqForm`: the form of an invertible matrix is left-separating.
* `Matrix.isometryOfMemUnitaryGroupOf`: an element of `unitaryGroupOf J` as an isometry of
  `sesqForm J`.

Mathlib's `Matrix.toLinearMapₛₗ₂'` is the same form written as a double sum; the separation
criteria of Mathlib for it (`Matrix.separatingLeft_toLinearMap₂'_iff`) are stated for bilinear
forms only.
-/

public section

namespace Matrix

variable {R : Type*} [CommRing R] [StarRing R] {n : Type*} [Fintype n]

/-- The sesquilinear form `(x, y) ↦ star x ⬝ᵥ J *ᵥ y` of a square matrix `J`. -/
def sesqForm (J : Matrix n n R) :
    (n → R) →ₛₗ[(starRingAut : R ≃+* R).toRingHom] (n → R) →ₗ[R] R :=
  LinearMap.mk₂'ₛₗ _ _ (fun x y ↦ star x ⬝ᵥ J *ᵥ y)
    (fun x x' y ↦ by simp [add_dotProduct])
    (fun c x y ↦ by simp [dotProduct, Finset.mul_sum, mul_assoc])
    (fun x y y' ↦ by simp [mulVec_add])
    (fun c x y ↦ by simp [mulVec_smul])

@[simp]
theorem sesqForm_apply (J : Matrix n n R) (x y : n → R) :
    sesqForm J x y = star x ⬝ᵥ J *ᵥ y :=
  (rfl)

variable [DecidableEq n]

/-- The sesquilinear form of an invertible matrix is left-separating. -/
theorem separatingLeft_sesqForm {J : Matrix n n R} (hJ : IsUnit J) :
    (sesqForm J).SeparatingLeft := by
  intro x hx
  have h : star x ᵥ* J = 0 := by
    ext i
    have := hx (Pi.single i 1)
    rwa [sesqForm_apply, dotProduct_mulVec, dotProduct_single, mul_one] at this
  have h' := congrArg (· ᵥ* J⁻¹) h
  simp only [vecMul_vecMul, mul_nonsing_inv _ ((isUnit_iff_isUnit_det J).1 hJ), vecMul_one,
    zero_vecMul] at h'
  simpa using h'

/-- An element of `unitaryGroupOf J` as an isometry of the sesquilinear form of `J`. -/
def isometryOfMemUnitaryGroupOf {J : Matrix n n R} {g : GL n R} (hg : g ∈ unitaryGroupOf J) :
    (sesqForm J).isometryGroup :=
  ⟨LinearEquiv.ofLinearMap (g : Matrix n n R).mulVecLin (↑g⁻¹ : Matrix n n R).mulVecLin
    (LinearMap.ext fun x ↦ by simp [mulVec_mulVec])
    (LinearMap.ext fun x ↦ by simp [mulVec_mulVec]),
    LinearMap.mem_isometryGroup_iff.2 fun x y ↦ by
      simp only [LinearEquiv.coe_ofLinearMap, mulVecLin_apply, sesqForm_apply]
      exact mem_unitaryGroupOf_iff_forall_dotProduct.1 hg x y⟩

@[simp]
theorem isometryOfMemUnitaryGroupOf_apply {J : Matrix n n R} {g : GL n R}
    (hg : g ∈ unitaryGroupOf J) (x : n → R) :
    (isometryOfMemUnitaryGroupOf hg : (n → R) ≃ₗ[R] (n → R)) x = (g : Matrix n n R) *ᵥ x :=
  (rfl)

end Matrix
