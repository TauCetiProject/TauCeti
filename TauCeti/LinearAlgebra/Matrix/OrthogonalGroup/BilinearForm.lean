/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.LinearAlgebra.BilinearForm.Isometry
import TauCeti.LinearAlgebra.BilinearForm.Diagonalization

/-!
# The isometry group of a form with an orthonormal basis

Let `B` be a bilinear form on a module `V` over a commutative ring, and let `v` be an orthonormal
basis of `V`: the matrix of `B` in `v` is the identity. Taking matrices in `v` identifies the
isometry group of `B` with the matrix orthogonal group
(`LinearMap.BilinForm.isometryGroupEquivOrthogonalGroup`). No condition on the characteristic is
needed, because the isometries preserve the bilinear form and not only its quadratic form. This is
the symmetric counterpart of `LinearMap.BilinForm.isometryGroupEquivGLSymplecticFin`.

Over a field in which every element is a square, such as an algebraically closed field, every
nondegenerate symmetric form on a finite-dimensional space that is zero or not alternating has an
orthonormal basis, so its isometry group is a matrix orthogonal group
(`LinearMap.BilinForm.IsSymm.nonempty_isometryGroup_mulEquiv_orthogonalGroup`).

## Main definitions

* `LinearMap.BilinForm.isometryGroupEquivOrthogonalGroup`: the isometry group of a form with an
  orthonormal basis is the matrix orthogonal group.

## Main results

* `LinearMap.BilinForm.IsSymm.nonempty_isometryGroup_mulEquiv_orthogonalGroup`: the isometry group
  of a nondegenerate symmetric form that is zero or not alternating, over a field in which every
  element is a square.
-/

public section

open Matrix Module TauCeti.BilinForm

namespace LinearMap.BilinForm

section CommRing

variable {R V n : Type*} [CommRing R] [AddCommGroup V] [Module R V] [Fintype n] [DecidableEq n]
  {B : LinearMap.BilinForm R V}

/-- **The isometry group of a form with an orthonormal basis `v` is the matrix orthogonal group**,
over any commutative ring: an isometry is sent to its matrix in `v`. -/
noncomputable def isometryGroupEquivOrthogonalGroup (v : Basis n R V)
    (hv : BilinForm.toMatrix v B = 1) : B.isometryGroup ≃* Matrix.orthogonalGroup n R where
  toFun g := ⟨LinearMap.toMatrix v v (g : V ≃ₗ[R] V).toLinearMap,
    (Matrix.mem_orthogonalGroup_iff' n R).2 <| by
      simpa [hv] using (isIsometry_iff_toMatrix v).1 (mem_isometryGroup.1 g.property)⟩
  invFun A := ⟨.ofLinearMap (Matrix.toLin v v A) (Matrix.toLin v v (A : Matrix n n R)ᵀ)
      (by rw [← Matrix.toLin_mul, (Matrix.mem_orthogonalGroup_iff n R).1 A.property,
        Matrix.toLin_one])
      (by rw [← Matrix.toLin_mul, (Matrix.mem_orthogonalGroup_iff' n R).1 A.property,
        Matrix.toLin_one]),
    mem_isometryGroup.2 <| (isIsometry_iff_toMatrix v).2 <| by
      simpa [hv] using (Matrix.mem_orthogonalGroup_iff' n R).1 A.property⟩
  left_inv g := Subtype.ext <| LinearEquiv.ext fun x ↦ by simp
  right_inv A := Subtype.ext <| by simp
  map_mul' g h := Subtype.ext <| LinearMap.toMatrix_mul v _ _

/-- The orthogonal matrix of an isometry is its matrix in the orthonormal basis. -/
@[simp]
theorem coe_isometryGroupEquivOrthogonalGroup_apply (v : Basis n R V)
    (hv : BilinForm.toMatrix v B = 1) (g : B.isometryGroup) :
    (isometryGroupEquivOrthogonalGroup v hv g : Matrix n n R) =
      LinearMap.toMatrix v v (g : V ≃ₗ[R] V).toLinearMap :=
  (rfl)

/-- The isometry of an orthogonal matrix is the linear map with this matrix in the orthonormal
basis. -/
@[simp]
theorem isometryGroupEquivOrthogonalGroup_symm_apply (v : Basis n R V)
    (hv : BilinForm.toMatrix v B = 1) (A : Matrix.orthogonalGroup n R) (x : V) :
    ((isometryGroupEquivOrthogonalGroup v hv).symm A : V ≃ₗ[R] V) x = Matrix.toLin v v A x :=
  (rfl)

end CommRing

/-- **The isometry group of a nondegenerate symmetric form that is zero or not alternating is a
matrix orthogonal group**, over a field in which every element is a square. In characteristic
different from two the last condition on the form is automatic. In characteristic two a symmetric
form can be alternating, and its isometry group is then symplectic. -/
theorem IsSymm.nonempty_isometryGroup_mulEquiv_orthogonalGroup {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] {B : LinearMap.BilinForm K V}
    (hsq : ∀ a : K, IsSquare a) (hB : B.IsSymm) (hnd : B.Nondegenerate) (h : B.IsAlt → B = 0) :
    Nonempty (B.isometryGroup ≃* Matrix.orthogonalGroup (Fin (finrank K V)) K) := by
  obtain ⟨v, hv⟩ := hB.exists_basis_toMatrix_eq_one hsq hnd h
  exact ⟨isometryGroupEquivOrthogonalGroup v hv⟩

end LinearMap.BilinForm
