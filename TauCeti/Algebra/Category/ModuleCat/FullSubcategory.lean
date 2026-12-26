/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.Algebra.Module.Submodule.Map
import TauCeti.CategoryTheory.Aut.Basic

/-!
# Isomorphisms in full subcategories of modules

An isomorphism in a full subcategory of `ModuleCat K` transports one `R`-submodule to another
exactly when its forward and inverse maps preserve membership. This criterion is used to compare
local lattices after restricting scalars.

Isomorphisms in such a subcategory are the linear equivalences of the underlying modules: two
objects are isomorphic exactly when they are linearly equivalent
(`ModuleCat.nonempty_iso_fullSubcategory_iff`), and an object has as many automorphisms as its
module has linear automorphisms (`ModuleCat.natCard_aut_fullSubcategory`).
-/

public section

open CategoryTheory

namespace ModuleCat

variable {K : Type*} [Ring K] {C : ObjectProperty (ModuleCat K)} {P Q : C.FullSubcategory}

/-- Two objects of a full subcategory of modules are isomorphic exactly when the underlying modules
are linearly equivalent. -/
theorem nonempty_iso_fullSubcategory_iff : Nonempty (P ≅ Q) ↔ Nonempty (P.obj ≃ₗ[K] Q.obj) :=
  ⟨fun ⟨e⟩ ↦ ⟨(C.ι.mapIso e).toLinearEquiv⟩, fun ⟨e⟩ ↦ ⟨C.isoMk e.toModuleIso⟩⟩

/-- An object of a full subcategory of modules has as many automorphisms as the underlying module
has linear automorphisms. -/
theorem natCard_aut_fullSubcategory (P : C.FullSubcategory) :
    Nat.card (Aut P) = Nat.card (P.obj ≃ₗ[K] P.obj) := by
  rw [← C.fullyFaithfulι.natCard_aut_obj]
  exact Nat.card_congr <| Aut.isoEquiv.trans
    ⟨Iso.toLinearEquiv, LinearEquiv.toModuleIso, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- An isomorphism identifies submodules after restricting scalars precisely when both maps
preserve membership. -/
theorem fullSubcategory_map_submodule_eq_iff (e : P ≅ Q) {R : Type*} [Semiring R]
    [SMul R K] [Module R P.obj] [Module R Q.obj] [IsScalarTower R K P.obj]
    [IsScalarTower R K Q.obj] (L : Submodule R P.obj) (M : Submodule R Q.obj) :
    L.map (e.hom.hom.hom.restrictScalars R) = M ↔
      (∀ v ∈ L, e.hom.hom v ∈ M) ∧ (∀ w ∈ M, e.inv.hom w ∈ L) := by
  have h := Submodule.map_equiv_eq_iff_mapsTo (M := P.obj) (M₂ := Q.obj)
    (LinearEquiv.restrictScalars (M := P.obj) (M₂ := Q.obj) R (C.ι.mapIso e).toLinearEquiv) L M
  simpa only [LinearEquiv.restrictScalars_toLinearMap, Iso.toLinearMap_toLinearEquiv,
    LinearEquiv.restrictScalars_symm_apply, LinearEquiv.restrictScalars_apply,
    Iso.toLinearEquiv_symm, Iso.toLinearEquiv_apply, Iso.symm_hom, Functor.mapIso_hom,
    Functor.mapIso_inv, ObjectProperty.ι_map] using h

end ModuleCat
