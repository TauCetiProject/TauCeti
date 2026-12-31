/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Length
public import TauCeti.AlgebraicGeometry.Modules.Stalk
import TauCeti.Algebra.Category.ModuleCat.Presheaf.Stalk
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Stalk
import TauCeti.Algebra.Module.Equiv.SpanSingleton

/-!
# Isomorphisms of sheaves of modules on stalks

A morphism of `𝒪_X`-modules on a scheme is an isomorphism exactly when all its linear stalk maps
`AlgebraicGeometry.Scheme.Modules.Hom.stalkₗ` are bijective. The stalk maps of an isomorphism
and of its inverse are mutually inverse, so they carry generators of the stalks to generators, and
isomorphic modules have stalks of the same length over the local rings of the scheme.
-/

public section

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Modules

universe u

/-- A morphism of `𝒪_X`-modules is an isomorphism exactly when its stalk maps are bijective. -/
theorem Hom.isIso_iff_forall_bijective_stalkₗ {X : Scheme.{u}} {M N : X.Modules} (φ : M ⟶ N) :
    IsIso φ ↔ ∀ x, Function.Bijective (φ.stalkₗ x) := by
  simp only [Hom.coe_stalkₗ]
  -- `φ.mapPresheaf` is by definition the morphism of presheaves of abelian groups under `φ.val`.
  exact SheafOfModules.isIso_iff_forall_bijective_stalkMap φ

/-- The stalk map of the inverse of an isomorphism undoes the stalk map of the isomorphism. -/
@[simp]
theorem stalkₗ_inv_stalkₗ_hom {X : Scheme.{u}} {M N : X.Modules} (e : M ≅ N) (x : X)
    (m : M.presheaf.stalk x) : e.inv.stalkₗ x (e.hom.stalkₗ x m) = m := by
  rw [← LinearMap.comp_apply, ← Hom.stalkₗ_comp, e.hom_inv_id, Hom.stalkₗ_id, LinearMap.id_apply]

/-- The stalk map of an isomorphism undoes the stalk map of its inverse. -/
@[simp]
theorem stalkₗ_hom_stalkₗ_inv {X : Scheme.{u}} {M N : X.Modules} (e : M ≅ N) (x : X)
    (m : N.presheaf.stalk x) : e.hom.stalkₗ x (e.inv.stalkₗ x m) = m :=
  stalkₗ_inv_stalkₗ_hom e.symm x m

/-- The stalk map of an isomorphism carries generators of the stalk exactly to generators. -/
theorem span_singleton_stalkₗ_hom_eq_top_iff {X : Scheme.{u}} {M N : X.Modules} (e : M ≅ N)
    (x : X) {m : M.presheaf.stalk x} :
    Submodule.span (X.presheaf.stalk x) {e.hom.stalkₗ x m} = ⊤ ↔
      Submodule.span (X.presheaf.stalk x) {m} = ⊤ := by
  let eₓ : M.presheaf.stalk x ≃ₗ[X.presheaf.stalk x] N.presheaf.stalk x :=
    PresheafOfModules.stalkLinearEquivCommRing x ((toPresheafOfModules X).mapIso e)
  have h : eₓ m = e.hom.stalkₗ x m := by
    rw [Hom.stalkₗ_eq_stalkMapCommRing]
    exact PresheafOfModules.stalkLinearEquivCommRing_apply x _ m
  rw [← h]
  exact eₓ.span_singleton_apply_eq_top_iff

/-- Isomorphic `𝒪_X`-modules have stalks of the same length over the local ring at every point. -/
theorem length_stalk_congr {X : Scheme.{u}} {M N : X.Modules} (e : M ≅ N) (x : X) :
    Module.length (X.presheaf.stalk x) (M.presheaf.stalk x) =
      Module.length (X.presheaf.stalk x) (N.presheaf.stalk x) :=
  (PresheafOfModules.stalkLinearEquivCommRing x ((toPresheafOfModules X).mapIso e)).length_eq

end AlgebraicGeometry.Scheme.Modules
