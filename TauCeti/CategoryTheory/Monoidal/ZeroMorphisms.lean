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
morphisms. If `Y ◁ g = 0` and a morphism `i ≫ p` factors through `Y`, then `(i ≫ p) ⊗ₘ g = 0`.
Similarly, `Z ◁ (f ⊗ₘ g) = 0` if `Z ◁ f` factors through an object on which `g` acts as zero. If
`Y ◁ f = 0` and `X ⊗ -` preserves zero morphisms, then `(X ⊗ Y) ◁ f = 0`.
-/

public section

open CategoryTheory MonoidalCategory Limits

universe v u

namespace CategoryTheory.MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasZeroMorphisms C] {X Y : C}

/-- Right whiskering by the tensor unit preserves and reflects zero morphisms. -/
theorem whiskerRight_tensorUnit_eq_zero_iff (f : X ⟶ Y) : f ▷ 𝟙_ C = 0 ↔ f = 0 := by
  rw [← cancel_mono (ρ_ Y).hom, rightUnitor_naturality, zero_comp,
    ← cancel_epi (ρ_ X).hom, comp_zero]

/-- Left whiskering by the tensor unit preserves and reflects zero morphisms. -/
theorem tensorUnit_whiskerLeft_eq_zero_iff (f : X ⟶ Y) : 𝟙_ C ◁ f = 0 ↔ f = 0 := by
  rw [← cancel_mono (λ_ Y).hom, leftUnitor_naturality, zero_comp,
    ← cancel_epi (λ_ X).hom, comp_zero]

end CategoryTheory.MonoidalCategory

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
