/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Functor.EpiMono

/-!
# Adjunctions whose unit is an isomorphism or an epimorphism at some objects

Let `L ⊣ R` be an adjunction. If the unit is an isomorphism at every object, then `L` is fully
faithful and its essential image consists of the objects at which the counit is an isomorphism; this
is in Mathlib. Here the unit is only assumed to be an isomorphism at some objects, such as the
vector bundles among all sheaves of modules when `L` is a pullback functor.

For two results the unit only has to be an epimorphism at one object. By the triangle identities it
becomes a split monomorphism after applying `L`, and it is one at `R X`. So if it is an epimorphism
at `A`, the counit is an isomorphism at `L A`, and if it is an epimorphism at `R X`, then `R` maps
the counit at `X` to an isomorphism.

If moreover the right adjoint reflects isomorphisms and the unit is an isomorphism at `R X`, then
the counit is an isomorphism at `X`, and `R` is surjective on morphisms out of `X`. The hypothesis
concerns the single object `X`; `R` is not assumed to be full or faithful.

## Main results

* `CategoryTheory.Adjunction.map_bijective_of_isIso_unit_app`: if the unit is an isomorphism at `B`,
  then `L` is bijective on morphisms into `B`.
* `CategoryTheory.Adjunction.isIso_counit_app_of_iso_of_epi_unit_app`: if the unit is an
  epimorphism at `A`, then the counit is an isomorphism at every object isomorphic to `L A`.
* `CategoryTheory.Adjunction.isIso_map_counit_app_of_epi_unit_app`: if the unit is an epimorphism
  at `R X`, then `R` maps the counit at `X` to an isomorphism.
* `CategoryTheory.Adjunction.exists_obj_iso_iff_of_isIso_unit_app`: if the unit is an isomorphism at
  the objects satisfying `P`, then `X` is isomorphic to `L A` for some `A` satisfying `P` if and
  only if `R X` satisfies `P` and the counit is an isomorphism at `X`.
* `CategoryTheory.Adjunction.isIso_counit_app_of_isIso_unit_app`: if `R` reflects isomorphisms and
  the unit is an isomorphism at `R X`, the counit is an isomorphism at `X`.
* `CategoryTheory.Adjunction.map_surjective_of_isIso_unit_app`: under the same hypotheses, every
  morphism `R X ⟶ R Y` is the image of a morphism `X ⟶ Y`.
-/

public section

namespace CategoryTheory.Adjunction

variable {C D : Type*} [Category* C] [Category* D] {L : D ⥤ C} {R : C ⥤ D} (adj : L ⊣ R)

/-- If the unit of `L ⊣ R` is an isomorphism at `B`, then `L` is bijective on morphisms into `B`. -/
theorem map_bijective_of_isIso_unit_app (A : D) {B : D} [IsIso (adj.unit.app B)] :
    Function.Bijective (L.map : (A ⟶ B) → (L.obj A ⟶ L.obj B)) := by
  -- The transpose of `L φ` is `φ` followed by the unit at `B`.
  have h : adj.homEquiv A (L.obj B) ∘ L.map = fun φ : A ⟶ B ↦ φ ≫ adj.unit.app B := by
    funext φ
    rw [Function.comp_apply, adj.homEquiv_unit]
    exact adj.unit_naturality φ
  refine (Function.Bijective.of_comp_iff' (adj.homEquiv A _).bijective _).mp ?_
  rw [h]
  exact (asIso (adj.unit.app B)).homToEquiv.bijective

/-- If the unit of `L ⊣ R` is an epimorphism at `A`, then the counit is an isomorphism at every
object isomorphic to `L A`. -/
theorem isIso_counit_app_of_iso_of_epi_unit_app {A : D} {X : C} (e : X ≅ L.obj A)
    [Epi (adj.unit.app A)] : IsIso (adj.counit.app X) := by
  have h := adj.left_triangle_components A
  have : IsSplitMono (L.map (adj.unit.app A)) := ⟨⟨_, h⟩⟩
  have := L.preservesEpimorphisms_of_adjunction adj
  have := isIso_of_epi_of_isSplitMono (L.map (adj.unit.app A))
  exact (NatTrans.isIso_app_iff_of_iso _ e).mpr <| .of_isIso_fac_left h

/-- If the unit of `L ⊣ R` is an epimorphism at `R X`, then `R` maps the counit at `X` to an
isomorphism. -/
theorem isIso_map_counit_app_of_epi_unit_app (X : C) [Epi (adj.unit.app (R.obj X))] :
    IsIso (R.map (adj.counit.app X)) := by
  have h := adj.right_triangle_components X
  have : IsSplitMono (adj.unit.app (R.obj X)) := ⟨⟨_, h⟩⟩
  have := isIso_of_epi_of_isSplitMono (adj.unit.app (R.obj X))
  exact .of_isIso_fac_left h

/-- If the unit of `L ⊣ R` is an isomorphism at every object satisfying `P`, then an object `X` is
isomorphic to `L A` for some `A` satisfying `P` if and only if `R X` satisfies `P` and the counit is
an isomorphism at `X`. -/
theorem exists_obj_iso_iff_of_isIso_unit_app (P : ObjectProperty D) [P.IsClosedUnderIsomorphisms]
    (hP : ∀ A, P A → IsIso (adj.unit.app A)) (X : C) :
    (∃ A, P A ∧ Nonempty (L.obj A ≅ X)) ↔ P (R.obj X) ∧ IsIso (adj.counit.app X) := by
  constructor
  · rintro ⟨A, hA, ⟨e⟩⟩
    have := hP A hA
    exact ⟨P.prop_of_iso (asIso (adj.unit.app A) ≪≫ R.mapIso e) hA,
      adj.isIso_counit_app_of_iso_of_epi_unit_app e.symm⟩
  · rintro ⟨hX, _⟩
    exact ⟨_, hX, ⟨asIso (adj.counit.app X)⟩⟩

variable [R.ReflectsIsomorphisms]

/-- If `R` reflects isomorphisms, the counit is an isomorphism at `X` as soon as the unit is an
isomorphism at `R X`. -/
theorem isIso_counit_app_of_isIso_unit_app (X : C) [IsIso (adj.unit.app (R.obj X))] :
    IsIso (adj.counit.app X) := by
  have := adj.isIso_map_counit_app_of_epi_unit_app X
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
