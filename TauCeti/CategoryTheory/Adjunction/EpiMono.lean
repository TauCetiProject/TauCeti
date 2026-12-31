/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Monic and epic units and counits

The left adjoint is injective on the morphisms to an object at which the unit is monic
(`CategoryTheory.Adjunction.map_injective_of_mono_unit_app`), and the right adjoint is injective on
the morphisms from an object at which the counit is epic.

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

/-- If the unit of `L ⊣ R` is monic at `Y`, then `L` is injective on morphisms to `Y`. Mathlib's
`Adjunction.faithful_L_of_mono_unit_app` is the case where the unit is monic at every object. -/
@[to_dual map_injective_of_epi_counit_app
  /-- If the counit of `L ⊣ R` is epic at `Y`, then `R` is injective on morphisms from `Y`.
  Mathlib's `Adjunction.faithful_R_of_epi_counit_app` is the case where the counit is epic at every
  object. -/]
theorem map_injective_of_mono_unit_app {C D : Type*} [Category* C] [Category* D] {L : C ⥤ D}
    {R : D ⥤ C} (adj : L ⊣ R) {X Y : C} [Mono (adj.unit.app Y)] :
    Function.Injective (L.map : (X ⟶ Y) → (L.obj X ⟶ L.obj Y)) := fun f g h ↦ by
  refine Mono.right_cancellation (f := adj.unit.app Y) _ _ ?_
  exact (adj.unit_naturality f).symm.trans <|
    (congrArg (fun k ↦ adj.unit.app X ≫ R.map k) h).trans (adj.unit_naturality g)

end CategoryTheory.Adjunction
