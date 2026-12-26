/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.CategoryTheory.Shift.CommShift
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# Whiskering on shifted objects

Let `C` be a monoidal category with shifts by an additive monoid, whose tensor product commutes with
the shifts in its first variable: the functors `- ⊗ Y` commute with the shifts, and the
transformations `- ◁ f` respect the comparison isomorphisms. This file expresses the whiskering
`X⟦a⟧ ◁ f` on a shifted object by a shifted morphism.

## Main results

* `CategoryTheory.MonoidalCategory.shift_whiskerLeft`: `X⟦a⟧ ◁ f` is conjugate to `(X ◁ f)⟦a⟧'`;
* `CategoryTheory.MonoidalCategory.shift_tensorUnit_whiskerLeft`: for a morphism `f` from the unit,
  `(𝟙_ C)⟦a⟧ ◁ f` agrees with `f⟦a⟧'` up to isomorphisms.
-/

public section

namespace CategoryTheory.MonoidalCategory

variable {C A : Type*} [Category* C] [MonoidalCategory C] [AddMonoid A] [HasShift C A]
  [∀ Y : C, (tensorRight Y).CommShift A]
  [∀ {Y Z : C} (f : Y ⟶ Z), NatTrans.CommShift ((curriedTensor C).flip.map f) A]

/-- In a monoidal category whose tensor product commutes with the shifts in the first variable,
whiskering on `X⟦a⟧` is conjugate to the shift of whiskering on `X`. -/
lemma shift_whiskerLeft (X : C) (a : A) {Y Z : C} (f : Y ⟶ Z) :
    X⟦a⟧ ◁ f = ((tensorRight Y).commShiftIso a).hom.app X ≫ (X ◁ f)⟦a⟧' ≫
      ((tensorRight Z).commShiftIso a).inv.app X := by
  simpa only [Functor.flip_obj_obj, curriedTensor_obj_obj, Functor.flip_map_app,
    curriedTensor_obj_map] using NatTrans.app_shift ((curriedTensor C).flip.map f) a X

/-- In a monoidal category whose tensor product commutes with the shifts in the first variable, a
morphism `f` from the unit acts on `(𝟙_ C)⟦a⟧` as its shift `f⟦a⟧'`, up to isomorphisms. -/
lemma shift_tensorUnit_whiskerLeft (a : A) {U : C} (f : 𝟙_ C ⟶ U) :
    (𝟙_ C)⟦a⟧ ◁ f = (ρ_ ((𝟙_ C)⟦a⟧)).hom ≫ f⟦a⟧' ≫ (ρ_ (U⟦a⟧)).inv ≫
      ((tensorRight (𝟙_ C)).commShiftIso a).hom.app U ≫ ((ρ_ U).hom ≫ (λ_ U).inv)⟦a⟧' ≫
        ((tensorRight U).commShiftIso a).inv.app (𝟙_ C) := by
  have h₁ := ((tensorRight (𝟙_ C)).commShiftIso a).hom.naturality f
  have h₂ : 𝟙_ C ◁ f = f ▷ 𝟙_ C ≫ (ρ_ U).hom ≫ (λ_ U).inv := by simp [← unitors_equal]
  dsimp at h₁
  rw [shift_whiskerLeft, h₂, Functor.map_comp, Category.assoc, ← reassoc_of% h₁,
    whiskerRight_id_assoc]

end CategoryTheory.MonoidalCategory
