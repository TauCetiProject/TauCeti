/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Comma.Over.Basic
import TauCeti.CategoryTheory.Comma.Over

/-!
# Lifts of a morphism in a slice category

Let `f : X ⟶ Y` and `y : T ⟶ Y` be morphisms of objects over `S`. A morphism `l : T ⟶ X` of the
underlying objects with `l ≫ f = y` is automatically a morphism over `S`. So the lifts of `y` along
`f` in the category of objects over `S` are the lifts of the underlying morphism
(`CategoryTheory.Over.Hom.liftEquiv`).
-/

public section

namespace CategoryTheory.Over.Hom

variable {C : Type*} [Category* C] {S : C} {T X Y : Over S}

/-- The lifts of `y : T ⟶ Y` along `f : X ⟶ Y` in the category of objects over `S` are the lifts of
the underlying morphism of `y` along that of `f`. -/
def liftEquiv (f : X ⟶ Y) (y : T ⟶ Y) :
    {x : T ⟶ X // x ≫ f = y} ≃ {l : T.left ⟶ X.left // l ≫ f.left = y.left} where
  toFun x := ⟨x.val.left, by rw [← Over.comp_left, x.property]⟩
  invFun l := ⟨Over.homMk l.val ((f.comp_hom_eq_of_comp_left_eq l.property).trans (Over.w y)),
    Over.OverMorphism.ext ((Over.comp_left _ _).trans l.property)⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem liftEquiv_apply_val (f : X ⟶ Y) (y : T ⟶ Y) (x : {x : T ⟶ X // x ≫ f = y}) :
    (f.liftEquiv y x).val = x.val.left :=
  (rfl)

@[simp]
theorem liftEquiv_symm_apply_val_left (f : X ⟶ Y) (y : T ⟶ Y)
    (l : {l : T.left ⟶ X.left // l ≫ f.left = y.left}) :
    ((f.liftEquiv y).symm l).val.left = l.val :=
  (rfl)

end CategoryTheory.Over.Hom
