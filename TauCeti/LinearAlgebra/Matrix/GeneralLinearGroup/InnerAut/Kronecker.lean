/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.StdBasis
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InnerAut
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Kronecker
import TauCeti.LinearAlgebra.Matrix.Kronecker.MulLeftMulRight

/-!
# The matrix of conjugation as a homomorphism

In the standard basis of matrix units, conjugation `X ↦ g X g⁻¹` by `g ∈ GLₙ(R)` has the matrix
`g ⊗ₖ (g⁻¹)ᵀ` (`Matrix.GeneralLinearGroup.toMatrix_stdBasis_innerAut`), since it is the
composite of left multiplication by `g` and right multiplication by `g⁻¹`
(`Matrix.toMatrix_stdBasis_mulLeft_comp_mulRight`). This file then packages
`g ↦ g ⊗ₖ (g⁻¹)ᵀ` as a group homomorphism `GLₙ(R) →* GL_{n×n}(R)`, the matrix form of the
conjugation representation of `GLₙ` on `Mₙ(R)`.

## Main definitions

* `Matrix.GeneralLinearGroup.innerAutMatrixHom`: the homomorphism `g ↦ g ⊗ₖ (g⁻¹)ᵀ`.

## Main results

* `Matrix.GeneralLinearGroup.toMatrix_stdBasis_innerAut`: in the basis of matrix units,
  conjugation by `g` has matrix `g ⊗ₖ (g⁻¹)ᵀ`.
* `Matrix.GeneralLinearGroup.innerAutMatrixHom_eq_one_of_mem_center`: `innerAutMatrixHom` is
  trivial on the centre.
* `Matrix.GeneralLinearGroup.map_innerAutMatrixHom`: `innerAutMatrixHom` commutes with reducing
  the entries.
* `Matrix.GeneralLinearGroup.congrLinearEquiv_innerAut`: transported along the coordinates of
  the basis of matrix units, conjugation by `g` is the automorphism with matrix
  `innerAutMatrixHom g`.
-/

public section

open scoped Kronecker

namespace Matrix.GeneralLinearGroup

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- **The matrix of conjugation.** In the standard basis of matrix units, conjugation
`X ↦ g X g⁻¹` by an invertible matrix `g` has the Kronecker product `g ⊗ₖ (g⁻¹)ᵀ` as its
matrix. -/
theorem toMatrix_stdBasis_innerAut (g : GL n R) :
    LinearMap.toMatrix (stdBasis R n n) (stdBasis R n n) (innerAut g).toLinearMap =
      (g : Matrix n n R) ⊗ₖ (↑g⁻¹ : Matrix n n R)ᵀ := by
  have hconj : (innerAut g).toLinearMap =
      LinearMap.mulLeft R (g : Matrix n n R) ∘ₗ LinearMap.mulRight R (↑g⁻¹ : Matrix n n R) :=
    LinearMap.ext fun X ↦ by simp [Matrix.mul_assoc]
  rw [hconj, toMatrix_stdBasis_mulLeft_comp_mulRight]

/-- The matrix `g ⊗ₖ (g⁻¹)ᵀ` of conjugation by `g` in the basis of matrix units, as a
homomorphism `GLₙ(R) →* GL_{n×n}(R)`. -/
noncomputable def innerAutMatrixHom : GL n R →* GL (n × n) R :=
  kroneckerHom.comp ((MonoidHom.id (GL n R)).prod inverseTranspose.toMonoidHom)

/-- The underlying matrix of `innerAutMatrixHom g` is the Kronecker product `g ⊗ₖ (g⁻¹)ᵀ`. -/
@[simp]
theorem coe_innerAutMatrixHom (g : GL n R) :
    (innerAutMatrixHom g : Matrix (n × n) (n × n) R) =
      (g : Matrix n n R) ⊗ₖ (↑g⁻¹ : Matrix n n R)ᵀ := by
  simp [innerAutMatrixHom, coe_kroneckerHom, coe_inverseTranspose]

/-- The matrix of conjugation by a central element is the identity. -/
theorem innerAutMatrixHom_eq_one_of_mem_center {g : GL n R}
    (hg : g ∈ Subgroup.center (GL n R)) : innerAutMatrixHom g = 1 := by
  refine Units.ext ?_
  rw [coe_innerAutMatrixHom, ← toMatrix_stdBasis_innerAut, (innerAut_eq_one_iff g).mpr hg,
    Units.val_one]
  exact LinearMap.toMatrix_one _

/-- Forming the matrix of conjugation commutes with reducing the entries. -/
@[simp]
theorem map_innerAutMatrixHom {S : Type*} [CommRing S] (f : R →+* S) (g : GL n R) :
    map f (innerAutMatrixHom g) = innerAutMatrixHom (map f g) := by
  refine Units.ext ?_
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [coe_innerAutMatrixHom, Matrix.GeneralLinearGroup.map_apply, kroneckerMap_apply,
    transpose_apply, map_mul, ← map_inv]

/-- Under the coordinates of the standard basis of matrix units, conjugation by `g` on `Mₙ(K)` is
the linear automorphism of `K^{n×n}` with matrix `innerAutMatrixHom g = g ⊗ₖ (g⁻¹)ᵀ`. -/
theorem congrLinearEquiv_innerAut {K : Type*} [Field K] (g : GL n K) :
    LinearMap.GeneralLinearGroup.congrLinearEquiv (stdBasis K n n).equivFun
        (LinearMap.GeneralLinearGroup.ofLinearEquiv (innerAut g).toLinearEquiv) =
      toLin (innerAutMatrixHom g) := by
  refine Units.ext (LinearMap.ext fun x ↦ ?_)
  obtain ⟨X, rfl⟩ := (stdBasis K n n).equivFun.surjective x
  simp only [LinearMap.GeneralLinearGroup.congrLinearEquiv_apply,
    LinearMap.GeneralLinearGroup.coe_ofLinearEquiv, LinearEquiv.trans_apply,
    coe_toLin, coe_innerAutMatrixHom, ← toMatrix_stdBasis_innerAut, Matrix.mulVecLin_apply,
    Module.Basis.equivFun_apply]
  exact ((innerAut g).toLinearMap.toMatrix_mulVec_repr (stdBasis K n n) (stdBasis K n n) X).symm

end Matrix.GeneralLinearGroup
