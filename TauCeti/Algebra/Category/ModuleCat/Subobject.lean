/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Subobject

/-!
# Submodules as categorical subobjects

The inverse of `ModuleCat.subobjectModule` represents a submodule by its subtype inclusion.
We identify the underlying object with the submodule and characterize factorization through
its arrow by pointwise membership.
-/

public section

open CategoryTheory

universe v u

namespace ModuleCat

variable {R : Type u} [Ring R] (M : ModuleCat.{v} R) (S : Submodule R M)

/-- The subobject associated to a submodule is represented by its subtype inclusion. -/
theorem subobjectModule_symm_apply :
    (M.subobjectModule).symm S = Subobject.mk (ofHom S.subtype) :=
  (rfl)

/-- The underlying object of the subobject associated to a submodule is isomorphic to
the submodule itself. -/
noncomputable def subobjectModuleSymmIso :
    ((M.subobjectModule).symm S : ModuleCat R) ≅ of R S :=
  Subobject.underlyingIso (ofHom S.subtype)

/-- Under the coordinate isomorphism, the subobject arrow is the subtype inclusion. -/
theorem subobjectModuleSymmIso_hom_comp_subtype :
    (M.subobjectModuleSymmIso S).hom ≫ ofHom S.subtype = ((M.subobjectModule).symm S).arrow :=
  Subobject.underlyingIso_hom_comp_eq_mk _

/-- A module morphism factors through the subobject of a submodule exactly when its
values lie in that submodule. -/
theorem subobjectModule_symm_factors_iff {N : ModuleCat.{v} R} (g : N ⟶ M) :
    ((M.subobjectModule).symm S).Factors g ↔ ∀ x, g x ∈ S := by
  rw [M.subobjectModule_symm_apply, Subobject.mk_factors_iff]
  -- Spell out the representative's source so that the morphism rewrites apply.
  change (∃ h : N ⟶ of R S, h ≫ ofHom S.subtype = g) ↔ _
  constructor
  · rintro ⟨h, hh⟩ x
    rw [← hh, comp_apply, ofHom_apply, Submodule.subtype_apply]
    exact (h x).property
  · intro hg
    exact ⟨ofHom (g.hom.codRestrict S hg), by
      rw [← ofHom_comp, LinearMap.subtype_comp_codRestrict, ofHom_hom]⟩

end ModuleCat
