/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import TauCeti.LinearAlgebra.LinearEquiv.Basic

/-!
# Isomorphisms in full subcategories of modules
-/

public section

open CategoryTheory

namespace ModuleCat

variable {K : Type*} [Ring K] {C : ObjectProperty (ModuleCat K)} {P Q : C.FullSubcategory}

/-- The inverse of a module isomorphism cancels its forward map on elements. -/
@[simp] theorem fullSubcategory_hom_inv_id_apply (e : P ≅ Q) (v : P.obj) :
    e.inv.hom (e.hom.hom v) = v :=
  ConcreteCategory.congr_hom (congrArg (·.hom) e.hom_inv_id) v

/-- A module isomorphism cancels its inverse on elements. -/
@[simp] theorem fullSubcategory_inv_hom_id_apply (e : P ≅ Q) (v : Q.obj) :
    e.hom.hom (e.inv.hom v) = v :=
  fullSubcategory_hom_inv_id_apply e.symm v

/-- An isomorphism identifies submodules over a smaller ring precisely when both maps
preserve membership. -/
theorem fullSubcategory_map_submodule_eq_iff (e : P ≅ Q) {R : Type*} [Semiring R]
    [SMul R K] [Module R P.obj] [Module R Q.obj] [IsScalarTower R K P.obj]
    [IsScalarTower R K Q.obj] (L : Submodule R P.obj) (M : Submodule R Q.obj) :
    L.map (e.hom.hom.hom.restrictScalars R) = M ↔
      (∀ v ∈ L, e.hom.hom v ∈ M) ∧ (∀ w ∈ M, e.inv.hom w ∈ L) :=
  let u : P.obj ≃ₗ[K] Q.obj := (C.ι.mapIso e).toLinearEquiv
  (u.restrictScalars R).map_submodule_eq_iff L M

end ModuleCat
