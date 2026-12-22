/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Category

/-!
# Naturality of the associator on tensor products of four morphisms

The two composites of whiskered associators that occur in the pentagon identity are natural for
tensor products of four morphisms:

* `Quiver.Hom.tensorHom_comp_whiskerLeft_associator_hom`: naturality of `W ◁ (α_ X Y Z).hom`;
* `Quiver.Hom.tensorHom_comp_associator_hom_comp_whiskerLeft`: naturality of
  `(α_ W (X ⊗ Y) Z).hom ≫ W ◁ (α_ X Y Z).hom`; the case in which the last factor is an identity is
  `Quiver.Hom.tensorHom_whiskerRight_comp_associator_hom_comp_whiskerLeft`.
-/

public section

open CategoryTheory MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- The whiskered associator `W ◁ (α_ X Y Z).hom` is natural in the four objects. -/
@[reassoc]
theorem Quiver.Hom.tensorHom_comp_whiskerLeft_associator_hom {W W' X X' Y Y' Z Z' : C}
    (f : W ⟶ W') (g : X ⟶ X') (h : Y ⟶ Y') (k : Z ⟶ Z') :
    (f ⊗ₘ (g ⊗ₘ h) ⊗ₘ k) ≫ W' ◁ (α_ X' Y' Z').hom =
      W ◁ (α_ X Y Z).hom ≫ (f ⊗ₘ g ⊗ₘ h ⊗ₘ k) := by
  simp only [← id_tensorHom, tensorHom_comp_tensorHom, associator_naturality, Category.comp_id,
    Category.id_comp]

/-- The composite of associators from `(W ⊗ X ⊗ Y) ⊗ Z` to `W ⊗ X ⊗ Y ⊗ Z` is natural in the four
objects. -/
@[reassoc]
theorem Quiver.Hom.tensorHom_comp_associator_hom_comp_whiskerLeft {W W' X X' Y Y' Z Z' : C}
    (f : W ⟶ W') (g : X ⟶ X') (h : Y ⟶ Y') (k : Z ⟶ Z') :
    ((f ⊗ₘ g ⊗ₘ h) ⊗ₘ k) ≫ (α_ W' (X' ⊗ Y') Z').hom ≫ W' ◁ (α_ X' Y' Z').hom =
      (α_ W (X ⊗ Y) Z).hom ≫ W ◁ (α_ X Y Z).hom ≫ (f ⊗ₘ g ⊗ₘ h ⊗ₘ k) := by
  rw [associator_naturality_assoc, Quiver.Hom.tensorHom_comp_whiskerLeft_associator_hom]

/-- Moving a tensor product of three morphisms, whiskered on the right, past the two associators
from `(W ⊗ X ⊗ Y) ⊗ Z` to `W ⊗ X ⊗ Y ⊗ Z`. -/
@[reassoc]
theorem Quiver.Hom.tensorHom_whiskerRight_comp_associator_hom_comp_whiskerLeft
    {W W' X X' Y Y' : C} (f : W ⟶ W') (g : X ⟶ X') (h : Y ⟶ Y') (Z : C) :
    (f ⊗ₘ g ⊗ₘ h) ▷ Z ≫ (α_ W' (X' ⊗ Y') Z).hom ≫ W' ◁ (α_ X' Y' Z).hom =
      (α_ W (X ⊗ Y) Z).hom ≫ W ◁ (α_ X Y Z).hom ≫ (f ⊗ₘ g ⊗ₘ h ⊗ₘ 𝟙 Z) := by
  rw [← tensorHom_id, Quiver.Hom.tensorHom_comp_associator_hom_comp_whiskerLeft]
