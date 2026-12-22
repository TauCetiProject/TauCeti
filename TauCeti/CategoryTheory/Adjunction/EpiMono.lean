/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Monic counits and epic units under composition with an equivalence

Precomposing an adjunction with an equivalence preserves monicity of each counit component.
Dually, postcomposing with an equivalence preserves epicity of each unit component.
-/

public section

namespace CategoryTheory.Adjunction

/-- If the counit of `adj` is monic at `M`, so is the counit of `e.toAdjunction.comp adj`. -/
@[to_dual epi_comp_unit_app_of_equivalence
  /-- If the unit of `adj` is epic at `M`, so is the unit of `adj.comp e.toAdjunction'`. -/]
theorem mono_comp_counit_app_of_equivalence
    {A B D : Type*} [Category* A] [Category* B] [Category* D]
    {L : B ⥤ D} {R : D ⥤ B} (adj : L ⊣ R) (e : A ≌ B) (M : D)
    [Mono (adj.counit.app M)] : Mono ((e.toAdjunction.comp adj).counit.app M) := by
  rw [comp_counit_app, Equivalence.toAdjunction_counit]
  exact mono_comp (L.mapIso (e.counitIso.app _)).hom _

end CategoryTheory.Adjunction
