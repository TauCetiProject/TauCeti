/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.ObjectProperty.ClosedUnderIsomorphisms

/-!
# Adjunctions whose unit is invertible at some objects

Let `L ⊣ R` be an adjunction. If the unit is an isomorphism at every object, `L` is fully faithful
and its essential image consists of the objects at which the counit is an isomorphism; this is in
Mathlib. Here the unit is only assumed to be an isomorphism at some objects of the source of `L`,
such as the vector bundles among all sheaves of modules when `L` is a pullback functor.

## Main results

* `CategoryTheory.Adjunction.map_bijective_of_isIso_unit_app`: if the unit is an isomorphism at `Y`,
  then `L` is bijective on morphisms into `Y`.
* `CategoryTheory.Adjunction.isIso_counit_app_of_isIso_unit_app`: if the unit is an isomorphism at
  `X`, then the counit is an isomorphism at every object isomorphic to `L X`.
* `CategoryTheory.Adjunction.exists_obj_iso_iff_of_isIso_unit_app`: if the unit is an isomorphism at
  the objects satisfying `P`, then `Z` is isomorphic to `L X` for some `X` satisfying `P` if and
  only if `R Z` satisfies `P` and the counit is an isomorphism at `Z`.
-/

public section

namespace CategoryTheory.Adjunction

variable {C D : Type*} [Category* C] [Category* D] {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)

/-- If the unit of `L ⊣ R` is an isomorphism at `Y`, then `L` is bijective on morphisms into `Y`. -/
theorem map_bijective_of_isIso_unit_app (X : C) {Y : C} [IsIso (adj.unit.app Y)] :
    Function.Bijective (L.map : (X ⟶ Y) → (L.obj X ⟶ L.obj Y)) := by
  -- The transpose of `L φ` is `φ` followed by the unit at `Y`.
  have h : adj.homEquiv X (L.obj Y) ∘ L.map = fun φ : X ⟶ Y ↦ φ ≫ adj.unit.app Y := by
    funext φ
    rw [Function.comp_apply, adj.homEquiv_unit]
    exact adj.unit_naturality φ
  refine (Function.Bijective.of_comp_iff' (adj.homEquiv X _).bijective _).mp ?_
  rw [h]
  exact (asIso (adj.unit.app Y)).homToEquiv.bijective

/-- If the unit of `L ⊣ R` is an isomorphism at `X`, then the counit is an isomorphism at every
object isomorphic to `L X`. -/
theorem isIso_counit_app_of_isIso_unit_app {X : C} [IsIso (adj.unit.app X)] {Z : D}
    (e : L.obj X ≅ Z) : IsIso (adj.counit.app Z) :=
  (NatTrans.isIso_app_iff_of_iso _ e).mp <| .of_isIso_fac_left (adj.left_triangle_components X)

/-- If the unit of `L ⊣ R` is an isomorphism at every object satisfying `P`, then an object `Z` is
isomorphic to `L X` for some `X` satisfying `P` if and only if `R Z` satisfies `P` and the counit is
an isomorphism at `Z`. -/
theorem exists_obj_iso_iff_of_isIso_unit_app (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms]
    (hP : ∀ X, P X → IsIso (adj.unit.app X)) (Z : D) :
    (∃ X, P X ∧ Nonempty (L.obj X ≅ Z)) ↔ P (R.obj Z) ∧ IsIso (adj.counit.app Z) := by
  constructor
  · rintro ⟨X, hX, ⟨e⟩⟩
    have := hP X hX
    exact ⟨P.prop_of_iso (asIso (adj.unit.app X) ≪≫ R.mapIso e) hX,
      adj.isIso_counit_app_of_isIso_unit_app e⟩
  · rintro ⟨hZ, _⟩
    exact ⟨_, hZ, ⟨asIso (adj.counit.app Z)⟩⟩

end CategoryTheory.Adjunction
