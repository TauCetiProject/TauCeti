/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero

/-!
# Whiskering of zero morphisms

The zero preservation law for a right tensoring functor also applies in whiskering notation.
Likewise, left whiskering sends zero to zero when tensoring on the right preserves zero
morphisms. The tensor product of two zero morphisms is always zero. If `Y ◁ g = 0` and a morphism
`i ≫ p` factors through `Y`, then `(i ≫ p) ⊗ₘ g = 0`. Similarly, `Z ◁ (f ⊗ₘ g) = 0` if `Z ◁ f`
factors through an object on which `g` acts as zero. If `Y ◁ f = 0` and `X ⊗ -` preserves zero
morphisms, then `(X ⊗ Y) ◁ f = 0`.
-/

public section

open CategoryTheory MonoidalCategory Limits

universe v u

namespace TauCeti

/-- Right whiskering by an object preserves zero maps whenever its tensor functor does. -/
@[simp]
theorem zero_whiskerRight_of_preservesZeroMorphisms {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [HasZeroMorphisms C] (X : C) [(tensorRight X).PreservesZeroMorphisms]
    {Y Z : C} : (0 : Y ⟶ Z) ▷ X = 0 :=
  -- The map of tensorRight X is definitionally right whiskering by X.
  (tensorRight X).map_zero _ _

/-- Whiskering on the left by an object sends zero to zero when tensoring on the right preserves
zero morphisms. -/
@[simp]
theorem whiskerLeft_zero_of_preservesZeroMorphisms {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [HasZeroMorphisms C] [(tensoringRight C).PreservesZeroMorphisms] (X : C)
    {Y Z : C} : X ◁ (0 : Y ⟶ Z) = 0 := by
  have h := congr_app ((tensoringRight C).map_zero Y Z) X
  simpa only [Functor.flip_map_app, curriedTensor_obj_map, zero_app] using h

/-- If `Y ◁ f = 0` and `X ⊗ -` preserves zero morphisms, then `(X ⊗ Y) ◁ f = 0`. -/
theorem _root_.CategoryTheory.MonoidalCategory.tensor_whiskerLeft_eq_zero {C : Type*} [Category* C]
    [MonoidalCategory C] [HasZeroMorphisms C] (X : C) [(tensorLeft X).PreservesZeroMorphisms]
    {Y A B : C} {f : A ⟶ B} (hf : Y ◁ f = 0) : (X ⊗ Y) ◁ f = 0 := by
  rw [tensor_whiskerLeft, hf, ← curriedTensor_obj_map, Functor.map_zero, zero_comp, comp_zero]

/-- If `Y ◁ g = 0` and a morphism `i ≫ p` factors through `Y`, then `(i ≫ p) ⊗ₘ g = 0`, written
here with whiskerings. -/
theorem _root_.Quiver.Hom.comp_whiskerRight_comp_whiskerLeft_eq_zero {C : Type*} [Category* C]
    [MonoidalCategory C] [HasZeroMorphisms C] {X Y Z A B : C} (i : X ⟶ Y) (p : Y ⟶ Z) {g : A ⟶ B}
    (hg : Y ◁ g = 0) :
    (i ≫ p) ▷ A ≫ Z ◁ g = 0 := by
  rw [comp_whiskerRight_assoc, ← whisker_exchange, hg, zero_comp, comp_zero]

/-- The tensor product of two zero morphisms is zero, although tensoring a zero morphism with an
object need not give zero. -/
@[simp]
theorem _root_.CategoryTheory.MonoidalCategory.zero_tensorHom_zero {C : Type*} [Category* C]
    [MonoidalCategory C] [HasZeroMorphisms C] (X Y X' Y' : C) :
    (0 : X ⟶ Y) ⊗ₘ (0 : X' ⟶ Y') = 0 := by
  -- The first factor passes through the unit, and tensoring with the unit preserves zero.
  have h := (0 : X ⟶ 𝟙_ C).comp_whiskerRight_comp_whiskerLeft_eq_zero (0 : 𝟙_ C ⟶ Y)
    (g := (0 : X' ⟶ Y')) (by simp)
  rwa [zero_comp, ← tensorHom_def] at h

/-- Let `Z ◁ f = h ≫ k` factor through `W`. If `W ◁ g` is zero after `h ▷ A'`, then
`Z ◁ (f ⊗ₘ g) = 0`. -/
theorem _root_.CategoryTheory.MonoidalCategory.whiskerLeft_tensorHom_eq_zero {C : Type*}
    [Category* C] [MonoidalCategory C] [HasZeroMorphisms C] {Z W A B A' B' : C} {f : A ⟶ B}
    {g : A' ⟶ B'} (h : Z ⊗ A ⟶ W) (k : W ⟶ Z ⊗ B) (hf : Z ◁ f = h ≫ k)
    (hg : h ▷ A' ≫ W ◁ g = 0) : Z ◁ (f ⊗ₘ g) = 0 := by
  have : Z ◁ (f ⊗ₘ g) = (α_ _ _ _).inv ≫ ((Z ◁ f) ▷ A' ≫ (Z ⊗ B) ◁ g) ≫ (α_ _ _ _).hom := by
    simp [tensorHom_def]
  rw [this, hf, comp_whiskerRight_assoc, ← whisker_exchange, reassoc_of% hg, zero_comp, zero_comp,
    comp_zero]

end TauCeti
