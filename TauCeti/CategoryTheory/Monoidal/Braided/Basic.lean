/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Braiding coherence and naturality lemmas

In a braided monoidal category, braiding an object `Z` past a morphism `f : A ⊗ A' ⟶ B`
or `g : B ⟶ A ⊗ A'` moves `Z` from one side of the morphism to the other. Splitting the
braiding of `Z` with `A ⊗ A'` into crossings with `A` and `A'` by the hexagon identities, the
crossing with one factor can be traded for the inverse crossing with the other factor, together
with a crossing of `Z` and `B`. With `B = 𝟙_ C` these identities move objects past evaluations
and coevaluations of exact pairings, for which no rigidity is needed; the crossing with `𝟙_ C`
is then given by unitors (`braiding_tensorUnit_left`, `braiding_tensorUnit_right`).

Two further identities in three objects trade a crossing of two factors followed by a braiding of
the third past one of them for a braiding past their tensor product followed by an inverse crossing
(`TauCeti.whiskerLeft_braiding_inv_comp_braiding_whiskerRight` and
`TauCeti.braiding_inv_whiskerRight_comp_whiskerLeft_braiding`).

The isomorphism `CategoryTheory.BraidedCategory.rightComm X Y Z : (X ⊗ Y) ⊗ Z ≅ (X ⊗ Z) ⊗ Y`
exchanges the second and the third of three objects by the braiding. The two directions are
`CategoryTheory.BraidedCategory.rightComm_hom` and `CategoryTheory.BraidedCategory.rightComm_inv`,
and it is natural (`CategoryTheory.BraidedCategory.rightComm_hom_naturality` and
`CategoryTheory.BraidedCategory.rightComm_inv_naturality`).

This file also records naturality of the double braiding in both arguments
(`TauCeti.braiding_comp_braiding_naturality_left` and
`TauCeti.braiding_comp_braiding_naturality_right`), its invariance under a retraction pair
(`TauCeti.whiskerRight_comp_braiding_comp_braiding_comp_whiskerRight`), naturality of the
re-associated crossing
`(α_ X Y Z).inv ≫ (β_ X Y).hom ▷ Z ≫ (α_ Y X Z).hom : X ⊗ (Y ⊗ Z) ⟶ Y ⊗ (X ⊗ Z)` of the first
two factors of a right-bracketed triple with respect to whiskered and tensor-product morphisms,
and the unitor identity `(λ_ X).hom ▷ 𝟙_ C ≫ (ρ_ X).hom` expressed through the braiding
`β_ X (𝟙_ C)` of `X` past the tensor unit.

Braiding `X ⊗ Y` past `Y' ⊗ X'` turns the nested contraction of `X' ⊗ X` inside `Y' ⊗ Y`, by any
morphisms `f : X' ⊗ X ⟶ 𝟙_ C` and `g : Y' ⊗ Y ⟶ 𝟙_ C`, into the braided contraction of `Y ⊗ Y'`
nested inside that of `X ⊗ X'`, up to the inverse double braiding of `Y' ⊗ X'`
(`TauCeti.braiding_comp_whiskerLeft_whiskerRight_comp`). For evaluations of exact pairings this is
the braided evaluation of a tensor product pairing, but no pairing is needed.

It also records that the inverse tensorator `δ` of a braided functor commutes with the braiding
(`CategoryTheory.Functor.δ_braiding`), the `δ`-form of `Functor.map_braiding`.
A lax braided functor also intertwines the inverse braidings at swapped inputs
(`CategoryTheory.Functor.LaxBraided.μ_comp_map_braiding_inv`).

To construct a braiding from isomorphisms `σ X Y : X ⊗ Y ≅ Y ⊗ X`, the second hexagon identity can
be proved as the first one for the inverse isomorphisms
(`CategoryTheory.BraidedCategory.hexagon_reverse_of_inv`).
-/

public section

open CategoryTheory MonoidalCategory BraidedCategory

universe v u

namespace TauCeti

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The hexagon identity for the second bracketing follows from the one for the first bracketing for
the inverse isomorphisms `(σ X Y).inv : Y ⊗ X ⟶ X ⊗ Y`, by taking inverses of both sides. -/
theorem _root_.CategoryTheory.BraidedCategory.hexagon_reverse_of_inv {D : Type*} [Category* D]
    [MonoidalCategory D] (σ : ∀ X Y : D, X ⊗ Y ≅ Y ⊗ X) (X Y Z : D)
    (h : (α_ Z X Y).hom ≫ (σ (X ⊗ Y) Z).inv ≫ (α_ X Y Z).hom =
      (σ X Z).inv ▷ Y ≫ (α_ X Z Y).hom ≫ X ◁ (σ Y Z).inv) :
    (α_ X Y Z).inv ≫ (σ (X ⊗ Y) Z).hom ≫ (α_ Z X Y).inv =
      X ◁ (σ Y Z).hom ≫ (α_ X Z Y).inv ≫ (σ X Z).hom ▷ Y := by
  have e : α_ Z X Y ≪≫ (σ (X ⊗ Y) Z).symm ≪≫ α_ X Y Z =
      whiskerRightIso (σ X Z).symm Y ≪≫ α_ X Z Y ≪≫ whiskerLeftIso X (σ Y Z).symm := Iso.ext h
  simpa using congrArg Iso.inv e

/-- Exchange the second and the third of three objects, by the braiding. -/
def _root_.CategoryTheory.BraidedCategory.rightComm (X Y Z : C) : (X ⊗ Y) ⊗ Z ≅ (X ⊗ Z) ⊗ Y :=
  α_ X Y Z ≪≫ whiskerLeftIso X (β_ Y Z) ≪≫ (α_ X Z Y).symm

/-- The exchange of the second and the third object, in terms of the braiding. -/
@[simp]
theorem _root_.CategoryTheory.BraidedCategory.rightComm_hom (X Y Z : C) :
    (rightComm X Y Z).hom = (α_ X Y Z).hom ≫ X ◁ (β_ Y Z).hom ≫ (α_ X Z Y).inv := (rfl)

/-- The inverse of the exchange of the second and the third object, in terms of the braiding. -/
@[simp]
theorem _root_.CategoryTheory.BraidedCategory.rightComm_inv (X Y Z : C) :
    (rightComm X Y Z).inv = (α_ X Z Y).hom ≫ X ◁ (β_ Y Z).inv ≫ (α_ X Y Z).inv := by
  simp [rightComm]

/-- The exchange of the second and the third object is natural in the three objects. -/
@[reassoc]
theorem _root_.CategoryTheory.BraidedCategory.rightComm_hom_naturality {X X' Y Y' Z Z' : C}
    (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    ((f ⊗ₘ g) ⊗ₘ h) ≫ (rightComm X' Y' Z').hom =
      (rightComm X Y Z).hom ≫ ((f ⊗ₘ h) ⊗ₘ g) := by
  simp only [rightComm_hom, Category.assoc, associator_naturality_assoc,
    ← associator_inv_naturality, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
    braiding_naturality, Category.id_comp, Category.comp_id]

/-- The inverse of the exchange of the second and the third object is natural in the three
objects. -/
@[reassoc]
theorem _root_.CategoryTheory.BraidedCategory.rightComm_inv_naturality {X X' Y Y' Z Z' : C}
    (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    ((f ⊗ₘ h) ⊗ₘ g) ≫ (rightComm X' Y' Z').inv =
      (rightComm X Y Z).inv ≫ ((f ⊗ₘ g) ⊗ₘ h) := by
  rw [Iso.comp_inv_eq, Category.assoc, rightComm_hom_naturality, Iso.inv_hom_id_assoc]

/-- Braiding `A` past `Z` and then applying `f : A ⊗ A' ⟶ B` after `Z` is braiding `A'` back
under `Z`, applying `f` before `Z`, and then braiding `B` past `Z`. -/
@[reassoc]
theorem braiding_whiskerRight_comp_whiskerLeft {A A' B : C} (Z : C) (f : A ⊗ A' ⟶ B) :
    (β_ A Z).hom ▷ A' ≫ (α_ Z A A').hom ≫ Z ◁ f =
      (α_ A Z A').hom ≫ A ◁ (β_ A' Z).inv ≫ (α_ A A' Z).inv ≫ f ▷ Z ≫ (β_ B Z).hom := by
  rw [braiding_naturality_left, braiding_tensor_left_hom]
  simp

/-- Braiding `Z` past `A` and then applying `f : A' ⊗ A ⟶ B` before `Z` is braiding `Z` back
under `A'`, applying `f` after `Z`, and then braiding `Z` past `B`. -/
@[reassoc]
theorem whiskerLeft_braiding_comp_whiskerRight {A A' B : C} (Z : C) (f : A' ⊗ A ⟶ B) :
    A' ◁ (β_ Z A).hom ≫ (α_ A' A Z).inv ≫ f ▷ Z =
      (α_ A' Z A).inv ≫ (β_ Z A').inv ▷ A ≫ (α_ Z A' A).hom ≫ Z ◁ f ≫ (β_ Z B).hom := by
  rw [braiding_naturality_right, braiding_tensor_right_hom]
  simp

/-- Applying `g : B ⟶ A ⊗ A'` after `Z` and then braiding `Z` past `A` is braiding `Z` past `B`,
applying `g` before `Z`, and then braiding `Z` back under `A'`. -/
@[reassoc]
theorem whiskerLeft_comp_braiding_whiskerRight {A A' B : C} (Z : C) (g : B ⟶ A ⊗ A') :
    Z ◁ g ≫ (α_ Z A A').inv ≫ (β_ Z A).hom ▷ A' =
      (β_ Z B).hom ≫ g ▷ Z ≫ (α_ A A' Z).hom ≫ A ◁ (β_ Z A').inv ≫ (α_ A Z A').inv := by
  rw [← braiding_naturality_right_assoc, braiding_tensor_right_hom]
  simp

/-- Applying `g : B ⟶ A' ⊗ A` before `Z` and then braiding `A` past `Z` is braiding `B` past `Z`,
applying `g` after `Z`, and then braiding `A'` back under `Z`. -/
@[reassoc]
theorem whiskerRight_comp_whiskerLeft_braiding {A A' B : C} (Z : C) (g : B ⟶ A' ⊗ A) :
    g ▷ Z ≫ (α_ A' A Z).hom ≫ A' ◁ (β_ A Z).hom =
      (β_ B Z).hom ≫ Z ◁ g ≫ (α_ Z A' A).inv ≫ (β_ A' Z).inv ▷ A ≫ (α_ A' Z A).hom := by
  rw [← braiding_naturality_left_assoc, braiding_tensor_left_hom]
  simp

/-- Crossing `Y` back under `X` behind `Z` and then braiding `Z` past `Y` is braiding `Z` past
`X ⊗ Y` and then crossing `X` back under `Y ⊗ Z`. -/
@[reassoc]
theorem whiskerLeft_braiding_inv_comp_braiding_whiskerRight (X Y Z : C) :
    Z ◁ (β_ Y X).inv ≫ (α_ Z Y X).inv ≫ (β_ Z Y).hom ▷ X =
      (β_ Z (X ⊗ Y)).hom ≫ (α_ X Y Z).hom ≫ (β_ (Y ⊗ Z) X).inv := by
  rw [← cancel_epi (Z ◁ (β_ Y X).hom), braiding_naturality_right_assoc]
  simp [braiding_tensor_right_hom, braiding_tensor_left_inv]

/-- Crossing `Y` back under `X` before `Z` and then braiding `X` past `Z` is braiding `X ⊗ Y` past
`Z` and then crossing `Z ⊗ X` back under `Y`. -/
@[reassoc]
theorem braiding_inv_whiskerRight_comp_whiskerLeft_braiding (X Y Z : C) :
    (β_ Y X).inv ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ (β_ X Z).hom =
      (β_ (X ⊗ Y) Z).hom ≫ (α_ Z X Y).inv ≫ (β_ Y (Z ⊗ X)).inv := by
  rw [← cancel_epi ((β_ Y X).hom ▷ Z), braiding_naturality_left_assoc]
  simp [braiding_tensor_left_hom, braiding_tensor_right_inv]

/-- Whiskering a morphism on the first factor of `X ⊗ (Y ⊗ Z)` commutes with swapping the first
two factors via `(α_ _ Y Z).inv ≫ (β_ _ Y).hom ▷ Z ≫ (α_ Y _ Z).hom`, moving the morphism onto
the middle factor. -/
@[reassoc]
theorem whiskerRight_comp_associator_inv_braiding_associator_hom {X X' : C} (f : X ⟶ X')
    (Y Z : C) :
    f ▷ (Y ⊗ Z) ≫ (α_ X' Y Z).inv ≫ (β_ X' Y).hom ▷ Z ≫ (α_ Y X' Z).hom =
      (α_ X Y Z).inv ≫ (β_ X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ (f ▷ Z) := by
  rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, braiding_naturality_left,
    comp_whiskerRight_assoc, associator_naturality_middle]

/-- Whiskering `f ⊗ₘ g` on the right two factors of `X ⊗ (Y ⊗ Z)` commutes with swapping the first
two factors via `(α_ X _ _).inv ≫ (β_ X _).hom ▷ _ ≫ (α_ _ X _).hom`, moving `f` onto the first
factor and `g` onto the third factor. -/
@[reassoc]
theorem whiskerLeft_tensorHom_comp_associator_inv_braiding_associator_hom (X : C)
    {Y Y' Z Z' : C} (f : Y ⟶ Y') (g : Z ⟶ Z') :
    X ◁ (f ⊗ₘ g) ≫ (α_ X Y' Z').inv ≫ (β_ X Y').hom ▷ Z' ≫ (α_ Y' X Z').hom =
      (α_ X Y Z).inv ≫ (β_ X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫ f ▷ (X ⊗ Z) ≫ Y' ◁ (X ◁ g) := by
  rw [tensorHom_def, MonoidalCategory.whiskerLeft_comp_assoc,
    associator_inv_naturality_right_assoc, whisker_exchange_assoc, associator_naturality_right,
    associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, braiding_naturality_right,
    comp_whiskerRight_assoc, associator_naturality_left_assoc]

/-- Whiskering `g` on the third factor of `X ⊗ (Y ⊗ Z)` commutes with swapping the first two
factors via `(α_ X _ _).inv ≫ (β_ X _).hom ▷ _ ≫ (α_ _ X _).hom`. -/
@[reassoc]
theorem whiskerLeft_whiskerLeft_comp_associator_inv_braiding_associator_hom (X Y : C)
    {Z Z' : C} (g : Z ⟶ Z') :
    X ◁ Y ◁ g ≫ (α_ X Y Z').inv ≫ (β_ X Y).hom ▷ Z' ≫ (α_ Y X Z').hom =
      (α_ X Y Z).inv ≫ (β_ X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ X ◁ g := by
  simpa using whiskerLeft_tensorHom_comp_associator_inv_braiding_associator_hom X (𝟙 Y) g

/-- **Unitors through the braiding with the unit.** The two ways of mapping
`(𝟙_ C ⊗ X) ⊗ 𝟙_ C` to `X` agree: whiskering the left unitor and applying the right unitor, or
reassociating, braiding `X` past the unit, reassociating back, and applying the unitors. -/
@[reassoc]
theorem leftUnitor_whiskerRight_comp_rightUnitor_eq (X : C) :
    (λ_ X).hom ▷ 𝟙_ C ≫ (ρ_ X).hom =
      (α_ (𝟙_ C) X (𝟙_ C)).hom ≫ 𝟙_ C ◁ (β_ X (𝟙_ C)).hom ≫
        (α_ (𝟙_ C) (𝟙_ C) X).inv ≫ (λ_ (𝟙_ C)).hom ▷ X ≫ (λ_ X).hom := by
  rw [braiding_tensorUnit_right]
  monoidal

/-- Naturality of the double braiding `(β_ X Y).hom ≫ (β_ Y X).hom` in its first argument. -/
@[reassoc]
theorem braiding_comp_braiding_naturality_left {X X' : C} (f : X ⟶ X') (Y : C) :
    f ▷ Y ≫ (β_ X' Y).hom ≫ (β_ Y X').hom = (β_ X Y).hom ≫ (β_ Y X).hom ≫ f ▷ Y := by
  rw [braiding_naturality_left_assoc, braiding_naturality_right]

/-- Naturality of the double braiding `(β_ X Y).hom ≫ (β_ Y X).hom` in its second argument. -/
@[reassoc]
theorem braiding_comp_braiding_naturality_right (X : C) {Y Y' : C} (f : Y ⟶ Y') :
    X ◁ f ≫ (β_ X Y').hom ≫ (β_ Y' X).hom = (β_ X Y).hom ≫ (β_ Y X).hom ≫ X ◁ f := by
  rw [braiding_naturality_right_assoc, braiding_naturality_left]

/-- Conjugating the double braiding `(β_ X' Y).hom ≫ (β_ Y X').hom` in its first argument by a
retraction pair `s ≫ r = 𝟙 X` recovers `(β_ X Y).hom ≫ (β_ Y X).hom`. -/
@[reassoc]
theorem whiskerRight_comp_braiding_comp_braiding_comp_whiskerRight {X X' : C}
    {s : X ⟶ X'} {r : X' ⟶ X} (Y : C) (h : s ≫ r = 𝟙 X) :
    s ▷ Y ≫ ((β_ X' Y).hom ≫ (β_ Y X').hom) ≫ r ▷ Y = (β_ X Y).hom ≫ (β_ Y X).hom := by
  rw [Category.assoc, braiding_comp_braiding_naturality_left_assoc, ← comp_whiskerRight, h,
    id_whiskerRight, Category.comp_id]

/-- **Braiding a nested contraction.** Let `f : X' ⊗ X ⟶ 𝟙_ C` and `g : Y' ⊗ Y ⟶ 𝟙_ C`. Braiding
`X ⊗ Y` past `Y' ⊗ X'` and then contracting `X' ⊗ X` by `f` inside `Y' ⊗ Y`, contracted by `g`, is
the inverse of the double braiding `β_{Y',X'} ≫ β_{X',Y'}` of `Y' ⊗ X'`, followed by the braided
contraction `(β_ Y Y').hom ≫ g` of `Y ⊗ Y'` nested inside the braided contraction
`(β_ X X').hom ≫ f` of `X ⊗ X'`. For the evaluations of exact pairings this is
`TauCeti.braiding_comp_tensor_evaluation`; no rigidity is needed. -/
theorem braiding_comp_whiskerLeft_whiskerRight_comp {X X' Y Y' : C} (f : X' ⊗ X ⟶ 𝟙_ C)
    (g : Y' ⊗ Y ⟶ 𝟙_ C) :
    (β_ (X ⊗ Y) (Y' ⊗ X')).hom ≫ (𝟙 _ ⊗≫ Y' ◁ (f ▷ Y) ⊗≫ g) =
      (X ⊗ Y) ◁ ((β_ X' Y').inv ≫ (β_ Y' X').inv) ⊗≫
        X ◁ (((β_ Y Y').hom ≫ g) ▷ X') ⊗≫ (β_ X X').hom ≫ f := by
  -- Expand the braiding of `X ⊗ Y` past `Y' ⊗ X'` into four elementary crossings. By
  -- `braiding_whiskerRight_comp_whiskerLeft`, the crossing of `X` past `Y'` is traded for one of
  -- `X'` under `Y'`, after which the loop of `X` closes. The crossings of `Y` past `Y' ⊗ X'` and of
  -- `X'` under `Y'` are then rearranged, by naturality of the braiding, into a crossing of `Y'`
  -- under `X'` followed by those of `Y` past `X' ⊗ Y'`, and the loop of `Y` closes in the same way.
  calc
    _ = 𝟙 _ ⊗≫ X ◁ (β_ Y Y').hom ▷ X' ⊗≫ (X ⊗ Y') ◁ (β_ Y X').hom ⊗≫
          ((β_ X Y').hom ▷ X' ≫ (α_ Y' X X').hom ≫ Y' ◁ ((β_ X X').hom ≫ f)) ▷ Y ⊗≫ g := by
      calc
        _ = 𝟙 _ ⊗≫ X ◁ (β_ Y Y').hom ▷ X' ⊗≫
              ((β_ X Y').hom ▷ (Y ⊗ X') ≫ (Y' ⊗ X) ◁ (β_ Y X').hom) ⊗≫
                Y' ◁ ((β_ X X').hom ≫ f) ▷ Y ⊗≫ g := by
          rw [braiding_tensor_right_hom (X ⊗ Y) Y' X', braiding_tensor_left_hom X Y Y',
            braiding_tensor_left_hom X Y X']
          monoidal
        _ = _ := by rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ X ◁ ((β_ Y Y').hom ▷ X' ⊗≫ Y' ◁ (β_ Y X').hom ⊗≫ (β_ X' Y').inv ▷ Y) ⊗≫
          (((β_ X X').hom ≫ f) ▷ (Y' ⊗ Y) ≫ 𝟙_ C ◁ g) ⊗≫ 𝟙 (𝟙_ C) := by
      rw [braiding_whiskerRight_comp_whiskerLeft, braiding_tensorUnit_left]; monoidal
    _ = 𝟙 _ ⊗≫ X ◁ ((β_ Y (Y' ⊗ X')).hom ≫ (β_ X' Y').inv ▷ Y) ⊗≫
          ((X ⊗ X') ◁ g ≫ ((β_ X X').hom ≫ f) ▷ 𝟙_ C) ⊗≫ 𝟙 (𝟙_ C) := by
      rw [← whisker_exchange, braiding_tensor_right_hom Y Y' X']; monoidal
    _ = 𝟙 _ ⊗≫ X ◁ (Y ◁ (β_ X' Y').inv ⊗≫
          ((β_ Y X').hom ▷ Y' ≫ (α_ X' Y Y').hom ≫ X' ◁ ((β_ Y Y').hom ≫ g))) ⊗≫
            ((β_ X X').hom ≫ f) := by
      rw [← braiding_naturality_right, braiding_tensor_right_hom Y X' Y']; monoidal
    _ = _ := by rw [braiding_whiskerRight_comp_whiskerLeft, braiding_tensorUnit_left]; monoidal

/-- The inverse tensorator `δ` of a braided functor intertwines the braiding of the images with the
image of the braiding. This is the `δ` counterpart of `Functor.map_braiding`. -/
@[reassoc]
theorem _root_.CategoryTheory.Functor.δ_braiding {D : Type*} [Category* D] [MonoidalCategory D]
    [BraidedCategory D] (F : C ⥤ D) [F.Braided] (X Y : C) :
    Functor.OplaxMonoidal.δ F X Y ≫ (β_ (F.obj X) (F.obj Y)).hom =
      F.map (β_ X Y).hom ≫ Functor.OplaxMonoidal.δ F Y X := by
  rw [← cancel_mono (Functor.LaxMonoidal.μ F Y X)]
  simp

/-- A lax braided functor preserves the inverse braidings in the other order. -/
@[reassoc]
lemma _root_.CategoryTheory.Functor.LaxBraided.μ_comp_map_braiding_inv
    {D : Type*} [Category* D] [MonoidalCategory D] [BraidedCategory D] (F : C ⥤ D)
    [F.LaxBraided] (X Y : C) :
    Functor.LaxMonoidal.μ F X Y ≫ F.map (β_ Y X).inv =
      (β_ (F.obj Y) (F.obj X)).inv ≫ Functor.LaxMonoidal.μ F Y X := by
  rw [Iso.eq_inv_comp, ← Functor.LaxBraided.braided_assoc, ← F.map_comp, Iso.hom_inv_id,
    F.map_id, Category.comp_id]

end TauCeti
