/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Functor.Const
public import Mathlib.CategoryTheory.Products.Basic
public import Mathlib.CategoryTheory.Whiskering

/-!
# Whiskering with constant functors

This file supplements `Mathlib.CategoryTheory.Functor.Const` with:
* `CategoryTheory.Functor.whiskerRight_const`: right-whiskering any natural transformation by a
  constant functor equals the identity.
* `CategoryTheory.Functor.whiskeringRightCompEvaluationConstIso`: natural isomorphism bundling
  `Functor.constComp J X F` in `F : C ⥤ D`.
* `CategoryTheory.Functor.prod'_const`: pairing a functor with a constant functor factors
  through the functor.
-/

public section

namespace CategoryTheory.Functor

universe v₁ v₂ v₃ u₁ u₂ u₃

/-- Right-whiskering any natural transformation `f : X ⟶ Y` by a constant functor
`(const C).obj B` is the identity natural transformation. -/
@[simp] lemma whiskerRight_const {J : Type u₁} [Category.{v₁} J] {C : Type u₂} [Category.{v₂} C]
    {D : Type u₃} [Category.{v₃} D] {X Y : J ⥤ C} (f : X ⟶ Y) (B : D) :
    whiskerRight f ((const C).obj B) = 𝟙 _ := by ext j; rfl

/-- Natural isomorphism bundling `Functor.constComp J X F` in `F : C ⥤ D`: evaluating
`whiskeringRight J C D` at `(const J).obj X` agrees naturally with evaluation at `X` followed by
`const J`. -/
def whiskeringRightCompEvaluationConstIso (J : Type u₁) [Category.{v₁} J]
    {C : Type u₂} [Category.{v₂} C] (D : Type u₃) [Category.{v₃} D] (X : C) :
    whiskeringRight J C D ⋙ (evaluation (J ⥤ C) (J ⥤ D)).obj ((const J).obj X) ≅
      (evaluation C D).obj X ⋙ const J :=
  NatIso.ofComponents (fun F ↦ constComp J X F) (fun _ ↦ by ext j; simp)

@[simp] lemma whiskeringRightCompEvaluationConstIso_hom_app (J : Type u₁) [Category.{v₁} J]
    {C : Type u₂} [Category.{v₂} C] (D : Type u₃) [Category.{v₃} D] (X : C) (F : C ⥤ D) :
    (whiskeringRightCompEvaluationConstIso J D X).hom.app F = (constComp J X F).hom := by
  simp [whiskeringRightCompEvaluationConstIso]

@[simp] lemma whiskeringRightCompEvaluationConstIso_inv_app (J : Type u₁) [Category.{v₁} J]
    {C : Type u₂} [Category.{v₂} C] (D : Type u₃) [Category.{v₃} D] (X : C) (F : C ⥤ D) :
    (whiskeringRightCompEvaluationConstIso J D X).inv.app F = (constComp J X F).inv := by
  simp [whiskeringRightCompEvaluationConstIso]

/-- Pairing a functor `F : C ⥤ D` with a constant functor factors through `F` followed by
pairing the identity on `D` with the same constant functor. -/
lemma prod'_const {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {E : Type u₃} [Category.{v₃} E] (F : C ⥤ D) (e : E) :
    F.prod' ((const C).obj e) = F ⋙ (𝟭 D).prod' ((const D).obj e) := by
  refine Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ by simp

end CategoryTheory.Functor
