/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Stalk
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Stalk

/-!
# Isomorphisms of sheaves of modules on stalks

A morphism of `𝒪_X`-modules on a scheme is an isomorphism exactly when all its linear stalk maps
`AlgebraicGeometry.Scheme.Modules.Hom.stalkₗ` are bijective.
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

end AlgebraicGeometry.Scheme.Modules
