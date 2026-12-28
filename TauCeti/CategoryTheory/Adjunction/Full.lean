/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Localization.Bousfield

/-!
# Adjunctions with a full right adjoint

For an adjunction `L ⊣ R`, composition with the unit gives a bijection on morphisms into
objects in the essential image of `R` as soon as `R` is full
(`CategoryTheory.Adjunction.unit_app_comp_bijective`). This extends
`CategoryTheory.unitCompPartialBijective` to right adjoints that need not be faithful.

-/

public section

namespace CategoryTheory.Adjunction

variable {C D : Type*} [Category* C] [Category* D] {L : D ⥤ C} {R : C ⥤ D} (adj : L ⊣ R) [R.Full]

/-- If the right adjoint is full, every morphism into an object in its essential image factors
uniquely through the unit. -/
theorem unit_app_comp_bijective (X : D) {Y : D} (hY : R.essImage Y) :
    Function.Bijective fun g : R.obj (L.obj X) ⟶ Y ↦ adj.unit.app X ≫ g := by
  suffices h : R.essImage.isLocal (adj.unit.app X) from h Y hY
  rw [← R.isoClosure_eq_essImage, ObjectProperty.isoClosure_isLocal]
  rintro _ ⟨Z, rfl⟩
  -- After the surjection `R.map`, composition with the unit is the bijection of the adjunction.
  have h : (fun g : R.obj (L.obj X) ⟶ R.obj Z ↦ adj.unit.app X ≫ g) ∘ R.map =
      adj.homEquiv X Z := by
    ext f
    exact (adj.homEquiv_unit X Z f).symm
  have hb := (adj.homEquiv X Z).bijective
  rw [← h] at hb
  exact ⟨hb.1.of_comp_right R.map_surjective, hb.2.of_comp⟩

end CategoryTheory.Adjunction
