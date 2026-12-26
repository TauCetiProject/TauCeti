/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Monoidal functors which respect the braiding on some objects

Let `F` be a strong monoidal functor between braided monoidal categories, not assumed to be braided.
If `F` sends the braidings of `X` with `Y` and of `X` with `Z` to braidings, then it does so for the
braiding of `X` with `Y ⊗ Z`, and similarly in the first argument. It always does so for the
braidings with the unit.
-/

public section

open CategoryTheory MonoidalCategory BraidedCategory Functor.LaxMonoidal

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor.Monoidal

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D]
  (F : C ⥤ D) [F.Monoidal]

/-- A strong monoidal functor respects the braiding with the unit on the right. -/
@[reassoc]
theorem μ_comp_map_braiding_tensorUnit_right_hom (X : C) :
    μ F X (𝟙_ C) ≫ F.map (β_ X (𝟙_ C)).hom =
      (β_ (F.obj X) (F.obj (𝟙_ C))).hom ≫ μ F (𝟙_ C) X := by
  rw [← cancel_epi (F.obj X ◁ ε F), braiding_naturality_right_assoc, braiding_tensorUnit_right,
    braiding_tensorUnit_right, Functor.map_comp, ← right_unitality_assoc, Category.assoc,
    left_unitality_inv]

/-- A strong monoidal functor respects the braiding with the unit on the left. -/
@[reassoc]
theorem μ_comp_map_braiding_tensorUnit_left_hom (X : C) :
    μ F (𝟙_ C) X ≫ F.map (β_ (𝟙_ C) X).hom =
      (β_ (F.obj (𝟙_ C)) (F.obj X)).hom ≫ μ F X (𝟙_ C) := by
  rw [← cancel_epi (ε F ▷ F.obj X), braiding_naturality_left_assoc, braiding_tensorUnit_left,
    braiding_tensorUnit_left, Functor.map_comp, ← left_unitality_assoc, Category.assoc,
    right_unitality_inv]

variable {F} {X Y Z : C}

/-- If a strong monoidal functor respects the braidings of `X` with `Y` and with `Z`, then it
respects the braiding of `X` with `Y ⊗ Z`. -/
@[reassoc]
theorem μ_comp_map_braiding_tensor_right_hom
    (hY : μ F X Y ≫ F.map (β_ X Y).hom = (β_ (F.obj X) (F.obj Y)).hom ≫ μ F Y X)
    (hZ : μ F X Z ≫ F.map (β_ X Z).hom = (β_ (F.obj X) (F.obj Z)).hom ≫ μ F Z X) :
    μ F X (Y ⊗ Z) ≫ F.map (β_ X (Y ⊗ Z)).hom =
      (β_ (F.obj X) (F.obj (Y ⊗ Z))).hom ≫ μ F (Y ⊗ Z) X := by
  rw [← cancel_epi (F.obj X ◁ μ F Y Z), braiding_naturality_right_assoc, braiding_tensor_right_hom,
    braiding_tensor_right_hom]
  simp only [Functor.map_comp, Category.assoc]
  rw [associativity_inv_assoc, ← μ_natural_left_assoc, ← comp_whiskerRight_assoc, hY,
    comp_whiskerRight_assoc, associativity_assoc, ← μ_natural_right_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, hZ, MonoidalCategory.whiskerLeft_comp_assoc,
    associativity_inv]

/-- If a strong monoidal functor respects the braidings of `X` and of `Y` with `Z`, then it
respects the braiding of `X ⊗ Y` with `Z`. -/
@[reassoc]
theorem μ_comp_map_braiding_tensor_left_hom
    (hX : μ F X Z ≫ F.map (β_ X Z).hom = (β_ (F.obj X) (F.obj Z)).hom ≫ μ F Z X)
    (hY : μ F Y Z ≫ F.map (β_ Y Z).hom = (β_ (F.obj Y) (F.obj Z)).hom ≫ μ F Z Y) :
    μ F (X ⊗ Y) Z ≫ F.map (β_ (X ⊗ Y) Z).hom =
      (β_ (F.obj (X ⊗ Y)) (F.obj Z)).hom ≫ μ F Z (X ⊗ Y) := by
  rw [← cancel_epi (μ F X Y ▷ F.obj Z), braiding_naturality_left_assoc, braiding_tensor_left_hom,
    braiding_tensor_left_hom]
  simp only [Functor.map_comp, Category.assoc]
  rw [associativity_assoc, ← μ_natural_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hY,
    MonoidalCategory.whiskerLeft_comp_assoc, associativity_inv_assoc, ← μ_natural_left_assoc,
    ← comp_whiskerRight_assoc, hX, comp_whiskerRight_assoc, associativity]

end CategoryTheory.Functor.Monoidal
