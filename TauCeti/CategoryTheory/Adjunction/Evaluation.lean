/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Evaluation

/-!
# The left adjoint of evaluation through its summands

Mathlib's `evaluationLeftAdjoint C a` sends `X : C` to the functor `t ↦ ∐ fun _ : a ⟶ t ↦ X`, and
`evaluationAdjunctionRight C a` is its adjunction with evaluation at `a : J`. This file gives the
inclusions of the summands, typed with the value of the functor, and computes the functor and the
adjunction through them.

## Main declarations

* `CategoryTheory.ιEvaluationLeftAdjoint`: the inclusion of the summand of `g : a ⟶ t`. It is
  `Sigma.ι` by `CategoryTheory.ιEvaluationLeftAdjoint_eq`.
* `CategoryTheory.evaluationLeftAdjoint_hom_ext`: morphisms out of a value of the left adjoint are
  equal if they agree on all summands.
* `CategoryTheory.ιEvaluationLeftAdjoint_map`: the maps of the functor reindex the summands.
* `CategoryTheory.evaluationAdjunctionRight_homEquiv_apply`: the adjunct of a morphism is its
  component at `a`, restricted to the summand of `𝟙 a`.
-/

public section

open CategoryTheory Limits

namespace CategoryTheory

universe v₁ v₂ u₁ u₂

variable {J : Type u₁} [Category.{v₁} J] {C : Type u₂} [Category.{v₂} C]
  [∀ a b : J, HasCoproductsOfShape (a ⟶ b) C]

/-- The inclusion of the summand of `g : a ⟶ t` into the value `∐ fun _ : a ⟶ t ↦ X` at `t` of the
left adjoint of evaluation at `a`. -/
noncomputable def ιEvaluationLeftAdjoint (X : C) {a t : J} (g : a ⟶ t) :
    X ⟶ ((evaluationLeftAdjoint C a).obj X).obj t :=
  Sigma.ι (fun _ : a ⟶ t ↦ X) g

/-- The inclusion of a summand is `Sigma.ι` for the coproduct which defines the left adjoint. -/
lemma ιEvaluationLeftAdjoint_eq (X : C) {a t : J} (g : a ⟶ t) :
    ιEvaluationLeftAdjoint X g = Sigma.ι (fun _ : a ⟶ t ↦ X) g := by
  rfl

/-- Morphisms out of a value of the left adjoint of evaluation are equal if they agree on all
summands. -/
lemma evaluationLeftAdjoint_hom_ext {X Y : C} {a t : J}
    {φ ψ : ((evaluationLeftAdjoint C a).obj X).obj t ⟶ Y}
    (h : ∀ g : a ⟶ t, ιEvaluationLeftAdjoint X g ≫ φ = ιEvaluationLeftAdjoint X g ≫ ψ) : φ = ψ :=
  Sigma.hom_ext _ _ h

/-- The left adjoint of evaluation sends `x : b ⟶ t` to the map reindexing the summands along
composition with `x`. -/
-- This is no `simp` lemma: Mathlib's `evaluationLeftAdjoint_obj_map` is one and rewrites the map on
-- the left-hand side to `Sigma.desc`, so the `simpNF` linter rejects the attribute.
@[reassoc]
lemma ιEvaluationLeftAdjoint_map (X : C) {a b t : J} (g : a ⟶ b) (x : b ⟶ t) :
    ιEvaluationLeftAdjoint X g ≫ ((evaluationLeftAdjoint C a).obj X).map x =
      ιEvaluationLeftAdjoint X (g ≫ x) :=
  Sigma.ι_comp_desc (fun g : a ⟶ b ↦ Sigma.ι (fun _ : a ⟶ t ↦ X) (g ≫ x)) g

/-- The adjunct of `φ` under evaluation at `a` is the component of `φ` at `a`, restricted to the
summand of `𝟙 a`. -/
@[simp]
lemma evaluationAdjunctionRight_homEquiv_apply {a : J} {X : C} {F : J ⥤ C}
    (φ : (evaluationLeftAdjoint C a).obj X ⟶ F) :
    dsimp% (evaluationAdjunctionRight C a).homEquiv X F φ =
      ιEvaluationLeftAdjoint X (𝟙 a) ≫ φ.app a := by
  rw [evaluationAdjunctionRight, Adjunction.mkOfHomEquiv_homEquiv]
  -- The equivalence given to `mkOfHomEquiv` has this value by definition. Mathlib has lemmas only
  -- for the unit and the counit.
  rfl

end CategoryTheory
