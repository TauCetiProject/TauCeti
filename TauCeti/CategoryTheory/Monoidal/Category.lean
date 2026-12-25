/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Naturality of the associator and interchange of partial closures

In a monoidal category, a tensor product of two morphisms can move past the associator. The two
morphisms on the middle factor then compose.

A morphism `f : X₁ ⊗ X₂ ⟶ X₁' ⊗ X₂'` can be closed on the left, by a cup and a cap on the factors
`X₁` and `X₁'`, and on the right, by a cup and a cap on the factors `X₂` and `X₂'`. The two
closures commute.

## Main declarations

* `Quiver.Hom.tensorHom_comp_whiskerLeft_associator_hom`: naturality of `W ◁ (α_ X Y Z).hom` for
  tensor products of four morphisms.
* `Quiver.Hom.tensorHom_comp_associator_hom_comp_whiskerLeft`: naturality of
  `(α_ W (X ⊗ Y) Z).hom ≫ W ◁ (α_ X Y Z).hom`; the case in which the last factor is an identity is
  `Quiver.Hom.tensorHom_whiskerRight_comp_associator_hom_comp_whiskerLeft`.
* `Quiver.Hom.whiskerLeft_tensorHom_associator_inv_tensorHom_whiskerRight`: the statement for the
  inverse associator.
* `Quiver.Hom.tensorHom_whiskerRight_associator_hom_whiskerLeft_tensorHom`: the statement for the
  associator.
* `CategoryTheory.MonoidalCategory.partialClosure_comm`: closing on the left commutes with closing
  on the right.
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The whiskered associator `W ◁ (α_ X Y Z).hom` is natural in the four objects. -/
@[reassoc]
theorem _root_.Quiver.Hom.tensorHom_comp_whiskerLeft_associator_hom {W W' X X' Y Y' Z Z' : C}
    (f : W ⟶ W') (g : X ⟶ X') (h : Y ⟶ Y') (k : Z ⟶ Z') :
    (f ⊗ₘ (g ⊗ₘ h) ⊗ₘ k) ≫ W' ◁ (α_ X' Y' Z').hom =
      W ◁ (α_ X Y Z).hom ≫ (f ⊗ₘ g ⊗ₘ h ⊗ₘ k) := by
  simp only [← id_tensorHom, tensorHom_comp_tensorHom, associator_naturality, Category.comp_id,
    Category.id_comp]

/-- The composite of associators from `(W ⊗ X ⊗ Y) ⊗ Z` to `W ⊗ X ⊗ Y ⊗ Z` is natural in the four
objects. -/
@[reassoc]
theorem _root_.Quiver.Hom.tensorHom_comp_associator_hom_comp_whiskerLeft {W W' X X' Y Y' Z Z' : C}
    (f : W ⟶ W') (g : X ⟶ X') (h : Y ⟶ Y') (k : Z ⟶ Z') :
    ((f ⊗ₘ g ⊗ₘ h) ⊗ₘ k) ≫ (α_ W' (X' ⊗ Y') Z').hom ≫ W' ◁ (α_ X' Y' Z').hom =
      (α_ W (X ⊗ Y) Z).hom ≫ W ◁ (α_ X Y Z).hom ≫ (f ⊗ₘ g ⊗ₘ h ⊗ₘ k) := by
  rw [associator_naturality_assoc, Quiver.Hom.tensorHom_comp_whiskerLeft_associator_hom]

/-- Moving a tensor product of three morphisms, whiskered on the right, past the two associators
from `(W ⊗ X ⊗ Y) ⊗ Z` to `W ⊗ X ⊗ Y ⊗ Z`. -/
@[reassoc]
theorem _root_.Quiver.Hom.tensorHom_whiskerRight_comp_associator_hom_comp_whiskerLeft
    {W W' X X' Y Y' : C} (f : W ⟶ W') (g : X ⟶ X') (h : Y ⟶ Y') (Z : C) :
    (f ⊗ₘ g ⊗ₘ h) ▷ Z ≫ (α_ W' (X' ⊗ Y') Z).hom ≫ W' ◁ (α_ X' Y' Z).hom =
      (α_ W (X ⊗ Y) Z).hom ≫ W ◁ (α_ X Y Z).hom ≫ (f ⊗ₘ g ⊗ₘ h ⊗ₘ 𝟙 Z) := by
  rw [← tensorHom_id, Quiver.Hom.tensorHom_comp_associator_hom_comp_whiskerLeft]

/-- Moving a tensor product of morphisms past the inverse associator: the two middle factors
compose. -/
@[reassoc]
theorem _root_.Quiver.Hom.whiskerLeft_tensorHom_associator_inv_tensorHom_whiskerRight
    {Z Z' A B X Y D : C} (a : A ⟶ X) (b : B ⟶ Y) (c : Z ⟶ Z') (d : X ⟶ D) :
    Z ◁ (a ⊗ₘ b) ≫ (α_ Z X Y).inv ≫ (c ⊗ₘ d) ▷ Y =
      (α_ Z A B).inv ≫ ((c ⊗ₘ (a ≫ d)) ⊗ₘ b) := by
  rw [← id_tensorHom, associator_inv_naturality_assoc, ← tensorHom_id, tensorHom_comp_tensorHom,
    tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]

/-- Moving a tensor product of morphisms past the associator: the two middle factors compose. -/
@[reassoc]
theorem _root_.Quiver.Hom.tensorHom_whiskerRight_associator_hom_whiskerLeft_tensorHom
    {Z Z' A B X Y D : C} (a : A ⟶ X) (b : B ⟶ Y) (c : Y ⟶ D) (d : Z ⟶ Z') :
    (a ⊗ₘ b) ▷ Z ≫ (α_ X Y Z).hom ≫ X ◁ (c ⊗ₘ d) =
      (α_ A B Z).hom ≫ (a ⊗ₘ ((b ≫ c) ⊗ₘ d)) := by
  rw [← tensorHom_id, associator_naturality_assoc, ← id_tensorHom, tensorHom_comp_tensorHom,
    tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]

/-- Closing a morphism `f : X₁ ⊗ X₂ ⟶ X₁' ⊗ X₂'` on the left, with the cup `a` and the cap `b`,
commutes with closing it on the right, with the cup `c` and the cap `d`. -/
theorem _root_.CategoryTheory.MonoidalCategory.partialClosure_comm {X₁ X₁' X₂ X₂' Y₁ Y₂ : C}
    (a : 𝟙_ C ⟶ Y₁ ⊗ X₁) (b : Y₁ ⊗ X₁' ⟶ 𝟙_ C) (c : 𝟙_ C ⟶ X₂ ⊗ Y₂) (d : X₂' ⊗ Y₂ ⟶ 𝟙_ C)
    (f : X₁ ⊗ X₂ ⟶ X₁' ⊗ X₂') :
    a ≫ Y₁ ◁ ((ρ_ X₁).inv ≫ X₁ ◁ c ≫ (α_ X₁ X₂ Y₂).inv ≫ f ▷ Y₂ ≫ (α_ X₁' X₂' Y₂).hom ≫
        X₁' ◁ d ≫ (ρ_ X₁').hom) ≫ b =
      c ≫ ((λ_ X₂).inv ≫ a ▷ X₂ ≫ (α_ Y₁ X₁ X₂).hom ≫ Y₁ ◁ f ≫ (α_ Y₁ X₁' X₂').inv ≫
        b ▷ X₂' ≫ (λ_ X₂').hom) ▷ Y₂ ≫ d := by
  calc
    _ = 𝟙 _ ⊗≫ (a ▷ 𝟙_ C ≫ (Y₁ ⊗ X₁) ◁ c) ⊗≫ Y₁ ◁ f ▷ Y₂ ⊗≫
          ((Y₁ ⊗ X₁') ◁ d ≫ b ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ c ≫ a ▷ (X₂ ⊗ Y₂)) ⊗≫ Y₁ ◁ f ▷ Y₂ ⊗≫
          (b ▷ (X₂' ⊗ Y₂) ≫ 𝟙_ C ◁ d) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange a c, whisker_exchange b d]
    _ = _ := by monoidal

end TauCeti
