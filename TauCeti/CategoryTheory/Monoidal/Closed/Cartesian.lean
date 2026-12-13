/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic

/-!
# Evaluating curried maps in cartesian closed categories

In a cartesian monoidal category, Mathlib records that evaluation undoes currying after
whiskering (`MonoidalClosed.whiskerLeft_curry_ihom_ev_app`). This file restates it for maps into
the product given by `CartesianMonoidalCategory.lift`: evaluating the pair of `a : W ⟶ A` and
`b ≫ curry f` gives the pair of `a` and `b` followed by `f`
(`MonoidalClosed.lift_curry_ihom_ev_app`).

The formula `MonoidalClosed.uncurry_lift_comp` describes the uncurried composite of two
families with the same parameter: evaluate the first family, then evaluate the second
while retaining that parameter.
-/

public section

namespace CategoryTheory.MonoidalClosed

open MonoidalCategory CartesianMonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

/-- Composing with the evaluation map `A ⊗ (A ⟶[C] Z) ⟶ Z` undoes currying. -/
@[reassoc]
lemma lift_curry_ihom_ev_app {A W Y Z : C} [Closed A] (a : W ⟶ A) (b : W ⟶ Y)
    (f : A ⊗ Y ⟶ Z) : lift a (b ≫ curry f) ≫ (ihom.ev A).app Z = lift a b ≫ f := by
  rw [← lift_whiskerLeft, Category.assoc, whiskerLeft_curry_ihom_ev_app]

/-- The identity family evaluates to the first projection. -/
@[simp]
lemma uncurry_id_eq_fst (A : C) [Closed A] :
    uncurry (id A) = fst A (𝟙_ C) := by
  rw [id_eq, uncurry_curry, rightUnitor_hom]

/-- Composing a family with the constant identity family on its source leaves it unchanged. -/
@[reassoc (attr := simp)]
lemma lift_toUnit_id_comp {A B P : C} [Closed A] (f : P ⟶ (ihom A).obj B) :
    lift (toUnit P ≫ id A) f ≫ comp A A B = f := by
  have pair : lift (toUnit P ≫ id A) f = f ≫ (λ_ _).inv ≫ id A ▷ _ := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [pair, Category.assoc, Category.assoc, id_comp, Category.comp_id]

/-- Composition of two internal families uses the same parameter in both evaluations. -/
lemma uncurry_lift_comp {A B D P : C} [Closed A] [Closed B]
    (f : P ⟶ (ihom A).obj B) (g : P ⟶ (ihom B).obj D) :
    uncurry (lift f g ≫ comp A B D) =
      lift (uncurry f) (snd A P) ≫ uncurry g := by
  rw [uncurry_natural_left, comp_eq, uncurry_curry, compTranspose_eq]
  have h : A ◁ lift f g ≫ (α_ A _ _).inv = lift (A ◁ f) (snd A P ≫ g) := by
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext <;> simp
    · simp
  rw [← Category.assoc, h, lift_whiskerRight_assoc]
  simp [uncurry_eq, lift_whiskerLeft_assoc]

/-- The uncurried composition map evaluates the two projections successively. -/
lemma uncurry_comp_eq_lift (A B D : C) [Closed A] [Closed B] :
    uncurry (comp A B D) =
      lift (uncurry (fst ((ihom A).obj B) ((ihom B).obj D))) (snd A _) ≫
        uncurry (snd ((ihom A).obj B) ((ihom B).obj D)) := by
  simpa only [lift_fst_snd, Category.id_comp] using
    uncurry_lift_comp (fst ((ihom A).obj B) ((ihom B).obj D)) (snd _ _)

end CategoryTheory.MonoidalClosed
