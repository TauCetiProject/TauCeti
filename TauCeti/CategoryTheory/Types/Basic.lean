/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.NatIso
public import Mathlib.CategoryTheory.Types.Basic

/-!
# Isomorphisms of functors to types

A natural transformation between functors to types is an isomorphism exactly when each of its
components is bijective (`CategoryTheory.FunctorToTypes.isIso_iff_bijective`): a natural
transformation is an isomorphism when its components are, and a map of types is an isomorphism
exactly when it is bijective.
-/

public section

universe w v u

namespace CategoryTheory.FunctorToTypes

/-- A natural transformation between functors to types is an isomorphism exactly when each of its
components is bijective. -/
theorem isIso_iff_bijective {C : Type u} [Category.{v} C] {F G : C ⥤ Type w} (σ : F ⟶ G) :
    IsIso σ ↔ ∀ X, Function.Bijective (σ.app X) := by
  rw [NatTrans.isIso_iff_isIso_app]
  exact forall_congr' fun X ↦ CategoryTheory.isIso_iff_bijective _

end CategoryTheory.FunctorToTypes
