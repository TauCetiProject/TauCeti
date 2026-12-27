/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Adjunctions whose unit is an isomorphism at an object in the image of the right adjoint

Let `L ⊣ R` be an adjunction whose right adjoint reflects isomorphisms. If the unit is an
isomorphism at `R X`, then the counit is an isomorphism at `X`, and `R` is surjective on morphisms
out of `X`. The hypothesis concerns the single object `X`; `R` is not assumed to be full or
faithful.

## Main results

* `CategoryTheory.Adjunction.isIso_counit_app_of_isIso_unit_app`: the counit is an isomorphism
  at `X`.
* `CategoryTheory.Adjunction.map_surjective_of_isIso_unit_app`: every morphism `R X ⟶ R Y` is the
  image of a morphism `X ⟶ Y`.
-/

public section

namespace CategoryTheory.Adjunction

variable {C D : Type*} [Category* C] [Category* D] {L : D ⥤ C} {R : C ⥤ D} (adj : L ⊣ R)
  [R.ReflectsIsomorphisms]

/-- If `R` reflects isomorphisms, the counit is an isomorphism at `X` as soon as the unit is an
isomorphism at `R X`. -/
theorem isIso_counit_app_of_isIso_unit_app (X : C) [IsIso (adj.unit.app (R.obj X))] :
    IsIso (adj.counit.app X) := by
  have : IsIso (R.map (adj.counit.app X)) :=
    IsIso.of_isIso_fac_left (adj.right_triangle_components X)
  exact isIso_of_reflects_iso _ R

/-- If `R` reflects isomorphisms and the unit is an isomorphism at `R X`, every morphism
`R X ⟶ R Y` is the image of a morphism `X ⟶ Y`. -/
theorem map_surjective_of_isIso_unit_app (X Y : C) [IsIso (adj.unit.app (R.obj X))] :
    Function.Surjective (R.map : (X ⟶ Y) → _) := fun f ↦ by
  have := adj.isIso_counit_app_of_isIso_unit_app X
  exact ⟨inv (adj.counit.app X) ≫ L.map f ≫ adj.counit.app Y, by
    rw [R.map_comp, R.map_inv, IsIso.inv_comp_eq, R.map_comp]
    rw [← cancel_epi (adj.unit.app (R.obj X))]
    simp⟩

end CategoryTheory.Adjunction
