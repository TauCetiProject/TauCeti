/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Semi
public import Mathlib.LinearAlgebra.TensorProduct.Tower
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# Isomorphisms of semimodules

An isomorphism in `SemimoduleCat R` whose forward map is a given linear equivalence has the
inverse of that equivalence as its inverse map. This reads the inverse of an isomorphism off a
computation of its forward map, through `CategoryTheory.Iso.toLinearEquivₛ`, whose value at an
element is given by `CategoryTheory.Iso.toLinearEquivₛ_apply`, and the value of its inverse by
`CategoryTheory.Iso.toLinearEquivₛ_symm_apply`. The linear maps of this equivalence
and of its inverse are those of the two directions of the isomorphism
(`CategoryTheory.Iso.toLinearMap_toLinearEquivₛ` and
`CategoryTheory.Iso.toLinearMap_symm_toLinearEquivₛ`).

The base changes of the two directions of an isomorphism in `SemimoduleCat R` cancel
(`CategoryTheory.Iso.baseChange_inv_baseChange_hom_apply` and
`CategoryTheory.Iso.baseChange_hom_baseChange_inv_apply`).
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace SemimoduleCat

variable {R : Type*} [Semiring R] {M N : SemimoduleCat R}

/-- If the forward map of an isomorphism of semimodules is the linear equivalence `f`, then its
inverse map is `f.symm`. -/
theorem inv_hom_eq_symm_toLinearMap (e : M ≅ N) {f : M ≃ₗ[R] N}
    (h : e.hom.hom = f.toLinearMap) : e.inv.hom = f.symm.toLinearMap := by
  obtain rfl : e.toLinearEquivₛ = f := LinearEquiv.toLinearMap_injective h
  rfl

end SemimoduleCat

namespace CategoryTheory.Iso

/-- The linear equivalence of an isomorphism of semimodules is its forward map on elements. -/
@[simp]
theorem toLinearEquivₛ_apply {R : Type*} [Semiring R] {M N : SemimoduleCat R} (e : M ≅ N) (x : M) :
    e.toLinearEquivₛ x = e.hom x := (rfl)

/-- The linear map of the linear equivalence of an isomorphism of semimodules is its forward map. -/
@[simp]
theorem toLinearMap_toLinearEquivₛ {R : Type*} [Semiring R] {M N : SemimoduleCat R} (e : M ≅ N) :
    e.toLinearEquivₛ.toLinearMap = e.hom.hom :=
  LinearMap.ext e.toLinearEquivₛ_apply

/-- The linear map of the inverse of the linear equivalence of an isomorphism of semimodules is its
inverse map. -/
@[simp]
theorem toLinearMap_symm_toLinearEquivₛ {R : Type*} [Semiring R] {M N : SemimoduleCat R}
    (e : M ≅ N) : e.toLinearEquivₛ.symm.toLinearMap = e.inv.hom :=
  (SemimoduleCat.inv_hom_eq_symm_toLinearMap e e.toLinearMap_toLinearEquivₛ.symm).symm

/-- The inverse of the linear equivalence of an isomorphism of semimodules is its inverse map on
elements. -/
@[simp]
theorem toLinearEquivₛ_symm_apply {R : Type*} [Semiring R] {M N : SemimoduleCat R} (e : M ≅ N)
    (y : N) : e.toLinearEquivₛ.symm y = e.inv y :=
  LinearMap.congr_fun e.toLinearMap_symm_toLinearEquivₛ y

variable {R : Type*} [CommSemiring R] {M N : SemimoduleCat R} (e : M ≅ N)
  (A : Type*) [Semiring A] [Algebra R A]

/-- The base change of the inverse of an isomorphism of semimodules undoes the base change of its
forward map. -/
@[simp]
theorem baseChange_inv_baseChange_hom_apply (x : A ⊗[R] M) :
    e.inv.hom.baseChange A (e.hom.hom.baseChange A x) = x :=
  LinearMap.baseChange_leftInverse
    (by rw [← SemimoduleCat.hom_comp, e.hom_inv_id, SemimoduleCat.hom_id]) x

/-- The base change of the forward map of an isomorphism of semimodules undoes the base change of
its inverse. -/
@[simp]
theorem baseChange_hom_baseChange_inv_apply (y : A ⊗[R] N) :
    e.hom.hom.baseChange A (e.inv.hom.baseChange A y) = y :=
  e.symm.baseChange_inv_baseChange_hom_apply A y

end CategoryTheory.Iso
