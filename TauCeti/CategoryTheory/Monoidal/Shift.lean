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
public import TauCeti.CategoryTheory.Monoidal.InvertibleObject
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import TauCeti.CategoryTheory.Monoidal.Subcategory

/-!
# Shifts in monoidal categories

Let `C` be a monoidal category with shifts by an additive monoid, and suppose that the functors
`- ⊗ Y` commute with the shifts. Then `X⟦a⟧` is isomorphic to `(𝟙_ C)⟦a⟧ ⊗ X`, so a class of objects
that is closed under tensoring with the shifts of the unit is stable under the shifts. If the shifts
are indexed by a group, then the shifts `(𝟙_ C)⟦a⟧` of the unit are invertible objects. If the
transformations `- ◁ f` respect the comparison isomorphisms, then the isomorphism above is natural
in `X`, and the whiskering `X⟦a⟧ ◁ f` on a shifted object is expressed by a shifted morphism.

## Main declarations

* `CategoryTheory.MonoidalCategory.shiftTensorUnitTensorIso`: the isomorphism
  `(𝟙_ C)⟦a⟧ ⊗ X ≅ X⟦a⟧`;
* `CategoryTheory.ObjectProperty.isStableUnderShift_of_tensorLE` and
  `CategoryTheory.ObjectProperty.isStableUnderShift_of_tensorLE_top`: a class of objects closed
  under isomorphisms and left tensoring by the shifts of the unit, or by all objects, is stable
  under the shifts;
* `CategoryTheory.MonoidalCategory.isInvertible_shift_tensorUnit`: the shifts of the unit are
  invertible;
* `CategoryTheory.MonoidalCategory.shift_whiskerLeft`: `X⟦a⟧ ◁ f` is conjugate to `(X ◁ f)⟦a⟧'`;
* `CategoryTheory.MonoidalCategory.shift_tensorUnit_whiskerLeft`: for a morphism `f` from the unit,
  `(𝟙_ C)⟦a⟧ ◁ f` agrees with `f⟦a⟧'` up to isomorphisms.
-/

public section

namespace CategoryTheory

open MonoidalCategory

namespace MonoidalCategory

variable {C A : Type*} [Category* C] [MonoidalCategory C] [AddMonoid A] [HasShift C A]
  [∀ Y : C, (tensorRight Y).CommShift A]

/-- If the functors `- ⊗ Y` commute with the shifts, then the shift of `X` is the tensor product of
the shift of the unit with `X`. -/
def shiftTensorUnitTensorIso (a : A) (X : C) : (𝟙_ C)⟦a⟧ ⊗ X ≅ X⟦a⟧ :=
  ((tensorRight X).commShiftIso a).app (𝟙_ C) ≪≫ (shiftFunctor C a).mapIso (λ_ X)

@[simp]
lemma shiftTensorUnitTensorIso_hom (a : A) (X : C) :
    (shiftTensorUnitTensorIso a X).hom =
      ((tensorRight X).commShiftIso a).hom.app (𝟙_ C) ≫ (λ_ X).hom⟦a⟧' := (rfl)

@[simp]
lemma shiftTensorUnitTensorIso_inv (a : A) (X : C) :
    (shiftTensorUnitTensorIso a X).inv =
      (λ_ X).inv⟦a⟧' ≫ ((tensorRight X).commShiftIso a).inv.app (𝟙_ C) := (rfl)

end MonoidalCategory

namespace ObjectProperty

variable {C A : Type*} [Category* C] [MonoidalCategory C] [AddMonoid A] [HasShift C A]
  [∀ Y : C, (tensorRight Y).CommShift A] (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms]

/-- Suppose that the functors `- ⊗ Y` commute with the shifts. Let `P` be a class of objects closed
under isomorphisms and under left tensoring by the objects of a class `Q`. If `Q` contains the
shifts of the unit, then `P` is stable under the shifts. -/
lemma isStableUnderShift_of_tensorLE (Q : ObjectProperty C) [TensorLE Q P P]
    (hQ : ∀ a : A, Q ((𝟙_ C)⟦a⟧)) : P.IsStableUnderShift A where
  isStableUnderShiftBy a := ⟨fun X hX ↦
    P.prop_of_iso (shiftTensorUnitTensorIso a X) (prop_tensor (hQ a) hX)⟩

/-- Suppose that the functors `- ⊗ Y` commute with the shifts. Then a class of objects closed under
isomorphisms and arbitrary left tensoring is stable under the shifts. -/
lemma isStableUnderShift_of_tensorLE_top [TensorLE (⊤ : ObjectProperty C) P P] :
    P.IsStableUnderShift A :=
  P.isStableUnderShift_of_tensorLE ⊤ fun _ ↦ trivial

end ObjectProperty

namespace MonoidalCategory

/-- In a monoidal category whose tensor product commutes with the shifts by a group in the first
variable, the shifts of the unit are invertible: `(𝟙_ C)⟦-a⟧` is a tensor inverse of
`(𝟙_ C)⟦a⟧`. -/
instance isInvertible_shift_tensorUnit {C A : Type*} [Category* C] [MonoidalCategory C] [AddGroup A]
    [HasShift C A] [∀ Y : C, (tensorRight Y).CommShift A] (a : A) : IsInvertible ((𝟙_ C)⟦a⟧) := by
  let e (b c : A) (h : c + b = 0) : (𝟙_ C)⟦b⟧ ⊗ (𝟙_ C)⟦c⟧ ≅ 𝟙_ C :=
    shiftTensorUnitTensorIso b _ ≪≫ (shiftFunctorCompIsoId C c b h).app _
  exact .of_tensorIso (Y := (𝟙_ C)⟦-a⟧) (e _ _ (neg_add_cancel a)) (e _ _ (add_neg_cancel a))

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

/-- The isomorphism `(𝟙_ C)⟦a⟧ ⊗ X ≅ X⟦a⟧` is natural in `X`. -/
@[reassoc]
lemma shiftTensorUnitTensorIso_hom_naturality (a : A) {X Y : C} (f : X ⟶ Y) :
    (𝟙_ C)⟦a⟧ ◁ f ≫ (shiftTensorUnitTensorIso a Y).hom =
      (shiftTensorUnitTensorIso a X).hom ≫ f⟦a⟧' := by
  simp [shift_whiskerLeft, ← Functor.map_comp]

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

end MonoidalCategory

end CategoryTheory
