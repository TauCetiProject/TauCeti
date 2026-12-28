/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import Mathlib.CategoryTheory.ObjectProperty.Shift
public import Mathlib.CategoryTheory.Shift.CommShift
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import TauCeti.CategoryTheory.Monoidal.Subcategory

/-!
# Shifts in monoidal categories

Let `C` be a monoidal category with shifts by an additive monoid, and suppose that the functors
`- ⊗ Y` commute with the shifts. Then `X⟦a⟧` is isomorphic to `(𝟙_ C)⟦a⟧ ⊗ X`, so a class of objects
that is closed under tensoring is stable under the shifts. If the transformations `- ◁ f` respect
the comparison isomorphisms, then the whiskering `X⟦a⟧ ◁ f` on a shifted object is expressed by a
shifted morphism.

## Main results

* `CategoryTheory.ObjectProperty.isStableUnderShift_of_tensorLE_top`: a class of objects closed
  under isomorphisms and arbitrary left tensoring is stable under the shifts;
* `CategoryTheory.MonoidalCategory.shift_whiskerLeft`: `X⟦a⟧ ◁ f` is conjugate to `(X ◁ f)⟦a⟧'`;
* `CategoryTheory.MonoidalCategory.shift_tensorUnit_whiskerLeft`: for a morphism `f` from the unit,
  `(𝟙_ C)⟦a⟧ ◁ f` agrees with `f⟦a⟧'` up to isomorphisms;
* `CategoryTheory.MonoidalCategory.commShiftIso_tensorLeft_hom_app_comp_shift_tensorHom` and
  `CategoryTheory.MonoidalCategory.commShiftIso_tensorRight_hom_app_comp_shift_tensorHom`: the
  comparison isomorphisms are natural in both variables, with versions for their inverses.
-/

public section

namespace CategoryTheory

open MonoidalCategory

/-- Suppose that the functors `- ⊗ Y` commute with the shifts. Then a class of objects closed under
isomorphisms and arbitrary left tensoring is stable under the shifts. -/
lemma ObjectProperty.isStableUnderShift_of_tensorLE_top {C A : Type*} [Category* C]
    [MonoidalCategory C] [AddMonoid A] [HasShift C A] [∀ Y : C, (tensorRight Y).CommShift A]
    (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms] [TensorLE (⊤ : ObjectProperty C) P P] :
    P.IsStableUnderShift A where
  isStableUnderShiftBy a := ⟨fun X hX ↦ (P.prop_shift_iff a X).2 <|
    -- The shift of `X` is isomorphic to the shift of the unit tensored with `X`.
    P.prop_of_iso (((tensorRight X).commShiftIso a).app (𝟙_ C) ≪≫ (shiftFunctor C a).mapIso (λ_ X))
      (prop_tensor_of_tensorLE_top _ hX)⟩

namespace MonoidalCategory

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

/-- The comparison of `- ⊗ Y` with the shifts is natural in both variables. -/
@[reassoc]
lemma commShiftIso_tensorRight_hom_app_comp_shift_tensorHom {X X' Y Y' : C} (f : X ⟶ X')
    (g : Y ⟶ Y') (a : A) :
    ((tensorRight Y).commShiftIso a).hom.app X ≫ (f ⊗ₘ g)⟦a⟧' =
      (f⟦a⟧' ⊗ₘ g) ≫ ((tensorRight Y').commShiftIso a).hom.app X' := by
  have h₁ := NatTrans.shift_app_comm ((curriedTensor C).flip.map g) a X'
  have h₂ := (tensorRight Y).commShiftIso_hom_naturality f a
  dsimp at h₁ h₂
  simp only [tensorHom_def, Functor.map_comp, Category.assoc]
  rw [← reassoc_of% h₂, h₁]

/-- The inverse of the comparison of `- ⊗ Y` with the shifts is natural in both variables. -/
@[reassoc]
lemma commShiftIso_tensorRight_inv_app_comp_tensorHom_shift {X X' Y Y' : C} (f : X ⟶ X')
    (g : Y ⟶ Y') (a : A) :
    ((tensorRight Y).commShiftIso a).inv.app X ≫ (f⟦a⟧' ⊗ₘ g) =
      (f ⊗ₘ g)⟦a⟧' ≫ ((tensorRight Y').commShiftIso a).inv.app X' := by
  rw [← cancel_epi (((tensorRight Y).commShiftIso a).hom.app X), Iso.hom_inv_id_app_assoc,
    commShiftIso_tensorRight_hom_app_comp_shift_tensorHom_assoc, Iso.hom_inv_id_app]
  exact (Category.comp_id _).symm

end MonoidalCategory

/-- The comparison of `X ⊗ -` with the shifts is natural in both variables. -/
@[reassoc]
lemma MonoidalCategory.commShiftIso_tensorLeft_hom_app_comp_shift_tensorHom {C A : Type*}
    [Category* C] [MonoidalCategory C] [AddMonoid A] [HasShift C A]
    [∀ X : C, (tensorLeft X).CommShift A]
    [∀ {X Y : C} (f : X ⟶ Y), NatTrans.CommShift ((curriedTensor C).map f) A]
    {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') (a : A) :
    ((tensorLeft X).commShiftIso a).hom.app Y ≫ (f ⊗ₘ g)⟦a⟧' =
      (f ⊗ₘ g⟦a⟧') ≫ ((tensorLeft X').commShiftIso a).hom.app Y' := by
  have h₁ := NatTrans.shift_app_comm ((curriedTensor C).map f) a Y'
  have h₂ := (tensorLeft X).commShiftIso_hom_naturality g a
  dsimp at h₁ h₂
  simp only [tensorHom_def', Functor.map_comp, Category.assoc]
  rw [← reassoc_of% h₂, h₁]

/-- The inverse of the comparison of `X ⊗ -` with the shifts is natural in both variables. -/
@[reassoc]
lemma MonoidalCategory.commShiftIso_tensorLeft_inv_app_comp_tensorHom_shift {C A : Type*}
    [Category* C] [MonoidalCategory C] [AddMonoid A] [HasShift C A]
    [∀ X : C, (tensorLeft X).CommShift A]
    [∀ {X Y : C} (f : X ⟶ Y), NatTrans.CommShift ((curriedTensor C).map f) A]
    {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') (a : A) :
    ((tensorLeft X).commShiftIso a).inv.app Y ≫ (f ⊗ₘ g⟦a⟧') =
      (f ⊗ₘ g)⟦a⟧' ≫ ((tensorLeft X').commShiftIso a).inv.app Y' := by
  rw [← cancel_epi (((tensorLeft X).commShiftIso a).hom.app Y), Iso.hom_inv_id_app_assoc,
    commShiftIso_tensorLeft_hom_app_comp_shift_tensorHom_assoc, Iso.hom_inv_id_app]
  exact (Category.comp_id _).symm

end CategoryTheory
