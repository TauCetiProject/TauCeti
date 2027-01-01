/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.CategoryTheory.Monoidal.Functor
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
are indexed by a group, then the shifts of an invertible object are invertible. If the
transformations `- ◁ f` respect the comparison isomorphisms, then the isomorphism above is natural
in `X`, and the whiskering `X⟦a⟧ ◁ f` on a shifted object is expressed by a shifted morphism.

## Main declarations

* `CategoryTheory.MonoidalCategory.shiftTensorUnitTensorIso`: the isomorphism
  `(𝟙_ C)⟦a⟧ ⊗ X ≅ X⟦a⟧`;
* `CategoryTheory.ObjectProperty.isStableUnderShift_of_tensorLE` and
  `CategoryTheory.ObjectProperty.isStableUnderShift_of_tensorLE_top`: a class of objects closed
  under isomorphisms and left tensoring by the shifts of the unit, or by all objects, is stable
  under the shifts;
* `CategoryTheory.MonoidalCategory.isInvertible_shift`: for shifts by a group, the shifts of an
  invertible object are invertible;
* `CategoryTheory.MonoidalCategory.shift_whiskerLeft`: `X⟦a⟧ ◁ f` is conjugate to `(X ◁ f)⟦a⟧'`;
* `CategoryTheory.MonoidalCategory.shift_tensorUnit_whiskerLeft`: for a morphism `f` from the unit,
  `(𝟙_ C)⟦a⟧ ◁ f` agrees with `f⟦a⟧'` up to isomorphisms;
* `CategoryTheory.MonoidalCategory.commShiftIso_tensorLeft_hom_app_comp_shift_tensorHom` and
  `CategoryTheory.MonoidalCategory.commShiftIso_tensorRight_hom_app_comp_shift_tensorHom`: the
  comparison isomorphisms are natural in both variables, with versions for their inverses and for
  whiskerings;
* `CategoryTheory.MonoidalCategory.IsCompatibleWithShift C A`: the comparison isomorphisms
  `X⟦a⟧ ⊗ Y ≅ (X ⊗ Y)⟦a⟧` are compatible with the associator;
* `CategoryTheory.MonoidalCategory.commShiftIso_tensorRight_rightUnitor`: if they are also natural
  in `Y`, then they are compatible with the right unitor;
* `CategoryTheory.MonoidalCategory.commShiftIso_tensorLeft_hom_app_μ_comp` and
  `CategoryTheory.MonoidalCategory.commShiftIso_tensorRight_hom_app_μ_comp`: the compatibility of
  tensorators with the shifts passes to composites of lax monoidal functors.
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

/-- The comparison of `- ⊗ Y` with the shifts is natural in the shifted variable. -/
@[reassoc]
lemma commShiftIso_tensorRight_hom_app_comp_shift_whiskerRight {X X' : C} (f : X ⟶ X') (Y : C)
    (a : A) :
    ((tensorRight Y).commShiftIso a).hom.app X ≫ (f ▷ Y)⟦a⟧' =
      f⟦a⟧' ▷ Y ≫ ((tensorRight Y).commShiftIso a).hom.app X' := by
  simpa using ((tensorRight Y).commShiftIso_hom_naturality f a).symm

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
variable, the shifts of an invertible object are invertible. In particular the shifts of the unit
are invertible: `(𝟙_ C)⟦-a⟧` is a tensor inverse of `(𝟙_ C)⟦a⟧`. -/
instance isInvertible_shift {C A : Type*} [Category* C] [MonoidalCategory C] [AddGroup A]
    [HasShift C A] [∀ Y : C, (tensorRight Y).CommShift A] (X : C) [IsInvertible X] (a : A) :
    IsInvertible (X⟦a⟧) := by
  let e (b c : A) (h : c + b = 0) : (𝟙_ C)⟦b⟧ ⊗ (𝟙_ C)⟦c⟧ ≅ 𝟙_ C :=
    shiftTensorUnitTensorIso b _ ≪≫ (shiftFunctorCompIsoId C c b h).app _
  have : IsInvertible ((𝟙_ C)⟦a⟧) :=
    .of_tensorIso (Y := (𝟙_ C)⟦-a⟧) (e _ _ (neg_add_cancel a)) (e _ _ (add_neg_cancel a))
  exact .of_iso (shiftTensorUnitTensorIso a X)

variable {C A : Type*} [Category* C] [MonoidalCategory C] [AddMonoid A] [HasShift C A]
  [∀ Y : C, (tensorRight Y).CommShift A]
  [∀ {Y Z : C} (f : Y ⟶ Z), NatTrans.CommShift ((curriedTensor C).flip.map f) A]

/-- In a monoidal category whose tensor product commutes with the shifts in the first variable,
naturally in the second, whiskering on `X⟦a⟧` is conjugate to the shift of whiskering on `X`. -/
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

/-- In a monoidal category whose tensor product commutes with the shifts in the first variable,
naturally in the second, a morphism `f` from the unit acts on `(𝟙_ C)⟦a⟧` as its shift `f⟦a⟧'`, up
to isomorphisms. -/
lemma shift_tensorUnit_whiskerLeft (a : A) {U : C} (f : 𝟙_ C ⟶ U) :
    (𝟙_ C)⟦a⟧ ◁ f = (ρ_ ((𝟙_ C)⟦a⟧)).hom ≫ f⟦a⟧' ≫ (ρ_ (U⟦a⟧)).inv ≫
      ((tensorRight (𝟙_ C)).commShiftIso a).hom.app U ≫ ((ρ_ U).hom ≫ (λ_ U).inv)⟦a⟧' ≫
        ((tensorRight U).commShiftIso a).inv.app (𝟙_ C) := by
  have h₁ := ((tensorRight (𝟙_ C)).commShiftIso a).hom.naturality f
  have h₂ : 𝟙_ C ◁ f = f ▷ 𝟙_ C ≫ (ρ_ U).hom ≫ (λ_ U).inv := by simp [← unitors_equal]
  dsimp at h₁
  rw [shift_whiskerLeft, h₂, Functor.map_comp, Category.assoc, ← reassoc_of% h₁,
    whiskerRight_id_assoc]

/-- The comparison of `- ⊗ Y` with the shifts is natural in `Y`. -/
@[reassoc]
lemma commShiftIso_tensorRight_hom_app_comp_shift_whiskerLeft (X : C) {Y Y' : C} (g : Y ⟶ Y')
    (a : A) :
    ((tensorRight Y).commShiftIso a).hom.app X ≫ (X ◁ g)⟦a⟧' =
      X⟦a⟧ ◁ g ≫ ((tensorRight Y').commShiftIso a).hom.app X := by
  simpa using NatTrans.shift_app_comm ((curriedTensor C).flip.map g) a X

/-- The comparison of `- ⊗ Y` with the shifts is natural in both variables. -/
@[reassoc]
lemma commShiftIso_tensorRight_hom_app_comp_shift_tensorHom {X X' Y Y' : C} (f : X ⟶ X')
    (g : Y ⟶ Y') (a : A) :
    ((tensorRight Y).commShiftIso a).hom.app X ≫ (f ⊗ₘ g)⟦a⟧' =
      (f⟦a⟧' ⊗ₘ g) ≫ ((tensorRight Y').commShiftIso a).hom.app X' := by
  rw [tensorHom_def, tensorHom_def, Functor.map_comp,
    commShiftIso_tensorRight_hom_app_comp_shift_whiskerRight_assoc,
    commShiftIso_tensorRight_hom_app_comp_shift_whiskerLeft, Category.assoc]

/-- The inverse of the comparison of `- ⊗ Y` with the shifts is natural in both variables. -/
@[reassoc]
lemma commShiftIso_tensorRight_inv_app_comp_tensorHom_shift {X X' Y Y' : C} (f : X ⟶ X')
    (g : Y ⟶ Y') (a : A) :
    ((tensorRight Y).commShiftIso a).inv.app X ≫ (f⟦a⟧' ⊗ₘ g) =
      (f ⊗ₘ g)⟦a⟧' ≫ ((tensorRight Y').commShiftIso a).inv.app X' := by
  rw [← cancel_epi (((tensorRight Y).commShiftIso a).hom.app X), Iso.hom_inv_id_app_assoc,
    commShiftIso_tensorRight_hom_app_comp_shift_tensorHom_assoc, Iso.hom_inv_id_app]
  simp

/-! ### Compatibility of the monoidal structure with the shifts -/

section IsCompatibleWithShift

variable (C A : Type*) [Category* C] [MonoidalCategory C] [AddMonoid A] [HasShift C A]
  [∀ Y : C, (tensorRight Y).CommShift A]

/-- A monoidal category `C` is compatible with the shifts if the isomorphisms
`X⟦a⟧ ⊗ Y ≅ (X ⊗ Y)⟦a⟧` are compatible with the associator. If they are also natural in `Y`, then
they are compatible with the right unitor
(`CategoryTheory.MonoidalCategory.commShiftIso_tensorRight_rightUnitor`). -/
class IsCompatibleWithShift : Prop where
  /-- A shift of the first factor of a triple tensor product can be moved out before or after
  applying the associator. -/
  commShiftIso_tensorRight_associator (X Y Z : C) (a : A) :
    ((tensorRight Y).commShiftIso a).hom.app X ▷ Z ≫
        ((tensorRight Z).commShiftIso a).hom.app (X ⊗ Y) ≫ (α_ X Y Z).hom⟦a⟧' =
      (α_ (X⟦a⟧) Y Z).hom ≫ ((tensorRight (Y ⊗ Z)).commShiftIso a).hom.app X

attribute [reassoc] IsCompatibleWithShift.commShiftIso_tensorRight_associator

export CategoryTheory.MonoidalCategory.IsCompatibleWithShift (
  commShiftIso_tensorRight_associator
  commShiftIso_tensorRight_associator_assoc)

variable {C A} [IsCompatibleWithShift C A]
  [∀ {Y Z : C} (f : Y ⟶ Z), NatTrans.CommShift ((curriedTensor C).flip.map f) A]

/-- The right unitor commutes with the shifts, if the isomorphisms `X⟦a⟧ ⊗ Y ≅ (X ⊗ Y)⟦a⟧` are
natural in `Y` and compatible with the associator. -/
@[reassoc (attr := simp)]
theorem commShiftIso_tensorRight_rightUnitor (X : C) (a : A) :
    ((tensorRight (𝟙_ C)).commShiftIso a).hom.app X ≫ (ρ_ X).hom⟦a⟧' = (ρ_ (X⟦a⟧)).hom := by
  -- For objects of the form `X ⊗ Y` this is the associator law with `𝟙_ C` as last factor.
  have key (Y : C) : ((tensorRight (𝟙_ C)).commShiftIso a).hom.app (X ⊗ Y) ≫
      (ρ_ (X ⊗ Y)).hom⟦a⟧' = (ρ_ ((X ⊗ Y)⟦a⟧)).hom := by
    have h : ((tensorRight Y).commShiftIso a).hom.app X ▷ 𝟙_ C ≫ (ρ_ ((X ⊗ Y)⟦a⟧)).hom =
        (ρ_ (X⟦a⟧ ⊗ Y)).hom ≫ ((tensorRight Y).commShiftIso a).hom.app X :=
      rightUnitor_naturality _
    rw [← cancel_epi (((tensorRight Y).commShiftIso a).hom.app X ▷ 𝟙_ C), h, rightUnitor_tensor_hom,
      Functor.map_comp, commShiftIso_tensorRight_associator_assoc,
      commShiftIso_tensorRight_hom_app_comp_shift_whiskerLeft, rightUnitor_tensor_hom_assoc]
  rw [← cancel_epi ((ρ_ X).hom⟦a⟧' ▷ 𝟙_ C),
    ← commShiftIso_tensorRight_hom_app_comp_shift_whiskerRight_assoc, ← Functor.map_comp,
    rightUnitor_naturality, Functor.map_comp, reassoc_of% key (𝟙_ C), rightUnitor_naturality]

end IsCompatibleWithShift

end MonoidalCategory

/-- The comparison of `X ⊗ -` with the shifts is natural in the shifted variable. -/
@[reassoc]
lemma MonoidalCategory.commShiftIso_tensorLeft_hom_app_comp_shift_whiskerLeft {C A : Type*}
    [Category* C] [MonoidalCategory C] [AddMonoid A] [HasShift C A]
    [∀ X : C, (tensorLeft X).CommShift A] (X : C) {Y Y' : C} (g : Y ⟶ Y') (a : A) :
    ((tensorLeft X).commShiftIso a).hom.app Y ≫ (X ◁ g)⟦a⟧' =
      X ◁ g⟦a⟧' ≫ ((tensorLeft X).commShiftIso a).hom.app Y' := by
  simpa using ((tensorLeft X).commShiftIso_hom_naturality g a).symm

/-- The comparison of `X ⊗ -` with the shifts is natural in `X`. -/
@[reassoc]
lemma MonoidalCategory.commShiftIso_tensorLeft_hom_app_comp_shift_whiskerRight {C A : Type*}
    [Category* C] [MonoidalCategory C] [AddMonoid A] [HasShift C A]
    [∀ X : C, (tensorLeft X).CommShift A]
    [∀ {X Y : C} (f : X ⟶ Y), NatTrans.CommShift ((curriedTensor C).map f) A]
    {X X' : C} (f : X ⟶ X') (Y : C) (a : A) :
    ((tensorLeft X).commShiftIso a).hom.app Y ≫ (f ▷ Y)⟦a⟧' =
      f ▷ Y⟦a⟧ ≫ ((tensorLeft X').commShiftIso a).hom.app Y := by
  simpa using NatTrans.shift_app_comm ((curriedTensor C).map f) a Y

/-- The comparison of `X ⊗ -` with the shifts is natural in both variables. -/
@[reassoc]
lemma MonoidalCategory.commShiftIso_tensorLeft_hom_app_comp_shift_tensorHom {C A : Type*}
    [Category* C] [MonoidalCategory C] [AddMonoid A] [HasShift C A]
    [∀ X : C, (tensorLeft X).CommShift A]
    [∀ {X Y : C} (f : X ⟶ Y), NatTrans.CommShift ((curriedTensor C).map f) A]
    {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') (a : A) :
    ((tensorLeft X).commShiftIso a).hom.app Y ≫ (f ⊗ₘ g)⟦a⟧' =
      (f ⊗ₘ g⟦a⟧') ≫ ((tensorLeft X').commShiftIso a).hom.app Y' := by
  rw [tensorHom_def', tensorHom_def', Functor.map_comp,
    commShiftIso_tensorLeft_hom_app_comp_shift_whiskerLeft_assoc,
    commShiftIso_tensorLeft_hom_app_comp_shift_whiskerRight, Category.assoc]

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
  simp

section Comp

variable {C D E A : Type*} [Category* C] [Category* D] [Category* E] [MonoidalCategory C]
  [MonoidalCategory D] [MonoidalCategory E] [AddMonoid A] [HasShift C A] [HasShift D A]
  [HasShift E A] (F : C ⥤ D) (G : D ⥤ E) [F.LaxMonoidal] [G.LaxMonoidal] [F.CommShift A]
  [G.CommShift A]

/-- If the tensorators of `F` and `G` commute with the shifts in the second variable, then so does
the tensorator of `F ⋙ G`. -/
lemma MonoidalCategory.commShiftIso_tensorLeft_hom_app_μ_comp [∀ X : C, (tensorLeft X).CommShift A]
    [∀ X : D, (tensorLeft X).CommShift A] [∀ X : E, (tensorLeft X).CommShift A] {X Y : C} {a : A}
    (hF : F.obj X ◁ (F.commShiftIso a).hom.app Y ≫
        ((tensorLeft (F.obj X)).commShiftIso a).hom.app (F.obj Y) ≫
          (Functor.LaxMonoidal.μ F X Y)⟦a⟧' =
      Functor.LaxMonoidal.μ F X (Y⟦a⟧) ≫ F.map (((tensorLeft X).commShiftIso a).hom.app Y) ≫
        (F.commShiftIso a).hom.app (X ⊗ Y))
    (hG : G.obj (F.obj X) ◁ (G.commShiftIso a).hom.app (F.obj Y) ≫
        ((tensorLeft (G.obj (F.obj X))).commShiftIso a).hom.app (G.obj (F.obj Y)) ≫
          (Functor.LaxMonoidal.μ G (F.obj X) (F.obj Y))⟦a⟧' =
      Functor.LaxMonoidal.μ G (F.obj X) ((F.obj Y)⟦a⟧) ≫
        G.map (((tensorLeft (F.obj X)).commShiftIso a).hom.app (F.obj Y)) ≫
          (G.commShiftIso a).hom.app (F.obj X ⊗ F.obj Y)) :
    (F ⋙ G).obj X ◁ ((F ⋙ G).commShiftIso a).hom.app Y ≫
        ((tensorLeft ((F ⋙ G).obj X)).commShiftIso a).hom.app ((F ⋙ G).obj Y) ≫
          (Functor.LaxMonoidal.μ (F ⋙ G) X Y)⟦a⟧' =
      Functor.LaxMonoidal.μ (F ⋙ G) X (Y⟦a⟧) ≫
        (F ⋙ G).map (((tensorLeft X).commShiftIso a).hom.app Y) ≫
          ((F ⋙ G).commShiftIso a).hom.app (X ⊗ Y) := by
  have h := G.commShiftIso_hom_naturality (Functor.LaxMonoidal.μ F X Y) a
  have hF' := congr_arg G.map hF
  simp only [Functor.map_comp] at hF'
  dsimp at h hF hG hF' ⊢
  simp only [Functor.commShiftIso_comp_hom_app, whiskerLeft_comp, Functor.map_comp, Category.assoc]
  rw [reassoc_of% hG, ← h, Functor.LaxMonoidal.μ_natural_right_assoc, reassoc_of% hF']

/-- If the tensorators of `F` and `G` commute with the shifts in the first variable, then so does
the tensorator of `F ⋙ G`. -/
lemma MonoidalCategory.commShiftIso_tensorRight_hom_app_μ_comp
    [∀ X : C, (tensorRight X).CommShift A] [∀ X : D, (tensorRight X).CommShift A]
    [∀ X : E, (tensorRight X).CommShift A] {X Y : C} {a : A}
    (hF : (F.commShiftIso a).hom.app X ▷ F.obj Y ≫
        ((tensorRight (F.obj Y)).commShiftIso a).hom.app (F.obj X) ≫
          (Functor.LaxMonoidal.μ F X Y)⟦a⟧' =
      Functor.LaxMonoidal.μ F (X⟦a⟧) Y ≫ F.map (((tensorRight Y).commShiftIso a).hom.app X) ≫
        (F.commShiftIso a).hom.app (X ⊗ Y))
    (hG : (G.commShiftIso a).hom.app (F.obj X) ▷ G.obj (F.obj Y) ≫
        ((tensorRight (G.obj (F.obj Y))).commShiftIso a).hom.app (G.obj (F.obj X)) ≫
          (Functor.LaxMonoidal.μ G (F.obj X) (F.obj Y))⟦a⟧' =
      Functor.LaxMonoidal.μ G ((F.obj X)⟦a⟧) (F.obj Y) ≫
        G.map (((tensorRight (F.obj Y)).commShiftIso a).hom.app (F.obj X)) ≫
          (G.commShiftIso a).hom.app (F.obj X ⊗ F.obj Y)) :
    ((F ⋙ G).commShiftIso a).hom.app X ▷ (F ⋙ G).obj Y ≫
        ((tensorRight ((F ⋙ G).obj Y)).commShiftIso a).hom.app ((F ⋙ G).obj X) ≫
          (Functor.LaxMonoidal.μ (F ⋙ G) X Y)⟦a⟧' =
      Functor.LaxMonoidal.μ (F ⋙ G) (X⟦a⟧) Y ≫
        (F ⋙ G).map (((tensorRight Y).commShiftIso a).hom.app X) ≫
          ((F ⋙ G).commShiftIso a).hom.app (X ⊗ Y) := by
  have h := G.commShiftIso_hom_naturality (Functor.LaxMonoidal.μ F X Y) a
  have hF' := congr_arg G.map hF
  simp only [Functor.map_comp] at hF'
  dsimp at h hF hG hF' ⊢
  simp only [Functor.commShiftIso_comp_hom_app, comp_whiskerRight, Functor.map_comp,
    Category.assoc]
  rw [reassoc_of% hG, ← h, Functor.LaxMonoidal.μ_natural_left_assoc, reassoc_of% hF']

end Comp

end CategoryTheory
