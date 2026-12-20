/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Module.Submodule.Map

/-!
# Isomorphisms in full subcategories of modules
-/

public section

open CategoryTheory

namespace ModuleCat

variable {K : Type*} [Ring K] {C : ObjectProperty (ModuleCat K)} {P Q : C.FullSubcategory}

/-- An isomorphism identifies submodules over a smaller ring precisely when both maps
preserve membership. -/
theorem fullSubcategory_map_submodule_eq_iff (e : P ≅ Q) {R : Type*} [Semiring R]
    [SMul R K] [Module R P.obj] [Module R Q.obj] [IsScalarTower R K P.obj]
    [IsScalarTower R K Q.obj] (L : Submodule R P.obj) (M : Submodule R Q.obj) :
    L.map (e.hom.hom.hom.restrictScalars R) = M ↔
      (∀ v ∈ L, e.hom.hom v ∈ M) ∧ (∀ w ∈ M, e.inv.hom w ∈ L) := by
  let e₀ : P.obj ≃ₗ[K] Q.obj := (C.ι.mapIso e).toLinearEquiv
  let u := e₀.restrictScalars R
  rw [le_antisymm_iff, Submodule.map_le_iff_le_comap]
  -- Repackage the restricted hom as the forward map of u so map_equiv_eq_comap_symm
  -- applies. Restricting scalars preserves the functions of both e.hom and e.inv.
  change _ ∧ M ≤ L.map u.toLinearMap ↔ _
  rw [Submodule.map_equiv_eq_comap_symm]
  rfl

end ModuleCat
