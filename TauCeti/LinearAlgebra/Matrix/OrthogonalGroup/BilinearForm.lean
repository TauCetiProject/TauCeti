/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.QuadraticForm
public import TauCeti.LinearAlgebra.SesquilinearForm.IsometryGroup
import TauCeti.LinearAlgebra.BilinearForm.Basic
import TauCeti.LinearAlgebra.BilinearForm.Diagonalization
import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Polar.Basic

/-!
# The isometry group of a form with an orthonormal basis

Let `B` be a bilinear form on a module `V` over a commutative ring in which two is regular, and
let `v` be an orthonormal basis of `V`: the matrix of `B` in `v` is the identity. Taking
coordinate matrices identifies the isometry group of `B` with the matrix orthogonal group
(`LinearMap.BilinForm.isometryGroupEquivOrthogonalGroup`). This is the symmetric counterpart of
`LinearMap.BilinForm.isometryGroupEquivGLSymplecticFin`.

Over a field of characteristic different from two in which every element is a square, such as an
algebraically closed field, every nondegenerate symmetric form on a finite-dimensional space has
an orthonormal basis, so its isometry group is a matrix orthogonal group
(`LinearMap.BilinForm.IsSymm.nonempty_isometryGroup_mulEquiv_orthogonalGroup`).

## Main definitions

* `LinearMap.BilinForm.isometryGroupEquivOrthogonalGroup`: the isometry group of a form with an
  orthonormal basis is the matrix orthogonal group.

## Main results

* `LinearMap.BilinForm.IsSymm.nonempty_isometryGroup_mulEquiv_orthogonalGroup`: the isometry group
  of a nondegenerate symmetric form over a quadratically closed field.
-/

public section

open Module TauCeti

namespace LinearMap.BilinForm

section CommRing

variable {R V n : Type*} [CommRing R] [AddCommGroup V] [Module R V] [Fintype n] [DecidableEq n]
  {B : LinearMap.BilinForm R V}

/-- A form with an orthonormal basis is the dot product of coordinates. -/
theorem apply_eq_dotProduct_of_toMatrix_eq_one {v : Basis n R V}
    (hv : BilinForm.toMatrix v B = 1) (x y : V) : B x y = v.equivFun x ⬝ᵥ v.equivFun y := by
  rw [BilinForm.apply_eq_dotProduct_toMatrix_mulVec v, hv, Matrix.one_mulVec,
    Basis.equivFun_apply, Basis.equivFun_apply]

/-- Orthonormal coordinates, as an isometry of the quadratic form `x ↦ B x x` with the standard
one. -/
private noncomputable def coordIsometry {v : Basis n R V} (hv : BilinForm.toMatrix v B = 1) :
    B.toQuadraticMap.IsometryEquiv (Matrix.toQuadraticForm' (1 : Matrix n n R)) :=
  ⟨v.equivFun, fun x ↦ by
    simpa [toQuadraticForm'_one_apply] using
      (apply_eq_dotProduct_of_toMatrix_eq_one hv x x).symm⟩

private theorem coordIsometry_apply {v : Basis n R V} (hv : BilinForm.toMatrix v B = 1) (x : V) :
    coordIsometry hv x = v.equivFun x := rfl

private theorem coordIsometry_symm_apply {v : Basis n R V} (hv : BilinForm.toMatrix v B = 1)
    (x : n → R) : (coordIsometry hv).symm x = v.equivFun.symm x := rfl

/-- **The isometry group of a form with an orthonormal basis `v` is the matrix orthogonal group**,
over a commutative ring in which two is regular: an isometry is sent to its matrix in `v`. -/
noncomputable def isometryGroupEquivOrthogonalGroup (h2 : IsSMulRegular R (2 : R))
    (v : Basis n R V) (hv : BilinForm.toMatrix v B = 1) :
    B.isometryGroup ≃* Matrix.orthogonalGroup n R :=
  (MulEquiv.subgroupCongr (QuadraticMap.orthogonalGroup_toQuadraticMap_eq_isometryGroup h2
    ⟨fun x y ↦ by
      rw [apply_eq_dotProduct_of_toMatrix_eq_one hv, apply_eq_dotProduct_of_toMatrix_eq_one hv,
        dotProduct_comm]⟩).symm).trans
    (orthogonalGroupEquivMatrix h2 (coordIsometry hv))

/-- The orthogonal matrix of an isometry is its matrix in the orthonormal basis. -/
@[simp]
theorem coe_isometryGroupEquivOrthogonalGroup_apply (h2 : IsSMulRegular R (2 : R))
    (v : Basis n R V) (hv : BilinForm.toMatrix v B = 1) (g : B.isometryGroup) :
    (isometryGroupEquivOrthogonalGroup h2 v hv g : Matrix n n R) =
      LinearMap.toMatrix v v (g : V ≃ₗ[R] V).toLinearMap := by
  ext i j
  simp [isometryGroupEquivOrthogonalGroup, LinearMap.toMatrix_apply, LinearMap.toMatrix'_apply,
    coordIsometry_apply, coordIsometry_symm_apply]

end CommRing

/-- **The isometry group of a nondegenerate symmetric form is a matrix orthogonal group**, over a
field of characteristic different from two in which every element is a square. -/
theorem IsSymm.nonempty_isometryGroup_mulEquiv_orthogonalGroup {K V : Type*} [Field K]
    [NeZero (2 : K)] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {B : LinearMap.BilinForm K V} (hsq : ∀ a : K, IsSquare a) (hB : B.IsSymm)
    (hnd : B.Nondegenerate) :
    Nonempty (B.isometryGroup ≃* Matrix.orthogonalGroup (Fin (finrank K V)) K) := by
  obtain ⟨v, hv⟩ := hB.exists_basis_toMatrix_eq_one hsq hnd fun h ↦
    TauCeti.BilinForm.eq_zero_of_isSymm_of_isAlt (IsUnit.mk0 _ two_ne_zero).isRegular.left hB h
  exact ⟨isometryGroupEquivOrthogonalGroup (IsSMulRegular.of_ne_zero two_ne_zero) v hv⟩

end LinearMap.BilinForm
