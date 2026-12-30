/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Evaluation
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim

/-!
# The left adjoint of evaluation through its summands

Mathlib's `evaluationLeftAdjoint C a` sends `X : C` to the functor `t ↦ ∐ fun _ : a ⟶ t ↦ X`, and
`evaluationAdjunctionRight C a` is its adjunction with evaluation at `a : J`. This file gives the
inclusions of the summands and the morphisms out of the coproduct, typed with the value of the
functor, and computes the functor and the adjunction through them.

## Main declarations

* `CategoryTheory.ιEvaluationLeftAdjoint`: the inclusion of the summand of `g : a ⟶ t`. It is
  `Sigma.ι` by `CategoryTheory.ιEvaluationLeftAdjoint_eq`.
* `CategoryTheory.evaluationLeftAdjoint_hom_ext`: morphisms out of a value of the left adjoint are
  equal if they agree on all summands.
* `CategoryTheory.evaluationLeftAdjointDesc`: the morphism out of a value of the left adjoint with
  given restrictions to the summands (`CategoryTheory.ιEvaluationLeftAdjoint_desc`). It is
  `Sigma.desc` by `CategoryTheory.evaluationLeftAdjointDesc_eq`.
* `CategoryTheory.ιEvaluationLeftAdjoint_map`: the maps of the functor
  `(evaluationLeftAdjoint C a).obj X` reindex the summands.
* `CategoryTheory.ιEvaluationLeftAdjoint_map_app`: the inclusion of a summand is natural in `X`.
* `CategoryTheory.evaluationAdjunctionRight_homEquiv_apply`: the adjunct of a morphism is its
  component at `a`, restricted to the summand of `𝟙 a`.
* `CategoryTheory.ιEvaluationLeftAdjoint_homEquiv_symm_app`: the inverse of this bijection, on each
  summand.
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
@[ext]
lemma evaluationLeftAdjoint_hom_ext {X Y : C} {a t : J}
    {φ ψ : ((evaluationLeftAdjoint C a).obj X).obj t ⟶ Y}
    (h : ∀ g : a ⟶ t, ιEvaluationLeftAdjoint X g ≫ φ = ιEvaluationLeftAdjoint X g ≫ ψ) : φ = ψ :=
  Sigma.hom_ext _ _ h

/-- The morphism out of the value at `t` of the left adjoint of evaluation at `a` which is `φ g` on
the summand of `g : a ⟶ t`. -/
noncomputable def evaluationLeftAdjointDesc {X Y : C} {a t : J} (φ : (a ⟶ t) → (X ⟶ Y)) :
    ((evaluationLeftAdjoint C a).obj X).obj t ⟶ Y :=
  Sigma.desc φ

/-- The morphism given on the summands is `Sigma.desc` for the coproduct which defines the left
adjoint. -/
lemma evaluationLeftAdjointDesc_eq {X Y : C} {a t : J} (φ : (a ⟶ t) → (X ⟶ Y)) :
    evaluationLeftAdjointDesc φ = Sigma.desc φ := by
  rfl

/-- The morphism given by `φ` on the summands restricts to `φ g` on the summand of `g`. -/
@[reassoc (attr := simp)]
lemma ιEvaluationLeftAdjoint_desc {X Y : C} {a t : J} (φ : (a ⟶ t) → (X ⟶ Y)) (g : a ⟶ t) :
    ιEvaluationLeftAdjoint X g ≫ evaluationLeftAdjointDesc φ = φ g :=
  Sigma.ι_comp_desc φ g

/-- The left adjoint of evaluation sends `x : b ⟶ t` to the map reindexing the summands along
composition with `x`. -/
-- This is no `simp` lemma: Mathlib's `evaluationLeftAdjoint_obj_map` is one and rewrites the map on
-- the left-hand side to `Sigma.desc`, so the `simpNF` linter rejects the attribute.
@[reassoc]
lemma ιEvaluationLeftAdjoint_map (X : C) {a b t : J} (g : a ⟶ b) (x : b ⟶ t) :
    ιEvaluationLeftAdjoint X g ≫ ((evaluationLeftAdjoint C a).obj X).map x =
      ιEvaluationLeftAdjoint X (g ≫ x) :=
  Sigma.ι_comp_desc (fun g : a ⟶ b ↦ Sigma.ι (fun _ : a ⟶ t ↦ X) (g ≫ x)) g

/-- The left adjoint of evaluation sends `f : X ⟶ Y` to the map which is `f` on each summand. -/
-- This is no `simp` lemma for the same reason: Mathlib's `evaluationLeftAdjoint_map_app` is one.
@[reassoc]
lemma ιEvaluationLeftAdjoint_map_app {X Y : C} (f : X ⟶ Y) {a t : J} (g : a ⟶ t) :
    ιEvaluationLeftAdjoint X g ≫ ((evaluationLeftAdjoint C a).map f).app t =
      f ≫ ιEvaluationLeftAdjoint Y g :=
  Sigma.ι_comp_desc (fun g : a ⟶ t ↦ f ≫ Sigma.ι (fun _ : a ⟶ t ↦ Y) g) g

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

/-- The morphism `(evaluationLeftAdjoint C a).obj X ⟶ F` adjunct to `f : X ⟶ F.obj a` is `f`
followed by `F.map g` on the summand of `g`. -/
@[reassoc (attr := simp)]
lemma ιEvaluationLeftAdjoint_homEquiv_symm_app {a t : J} {X : C} {F : J ⥤ C} (f : X ⟶ F.obj a)
    (g : a ⟶ t) :
    ιEvaluationLeftAdjoint X g ≫
        (dsimp% ((evaluationAdjunctionRight C a).homEquiv X F).symm f).app t =
      f ≫ F.map g := by
  obtain ⟨φ, rfl⟩ := ((evaluationAdjunctionRight C a).homEquiv X F).surjective f
  rw [Equiv.symm_apply_apply, evaluationAdjunctionRight_homEquiv_apply, Category.assoc,
    ← φ.naturality, ιEvaluationLeftAdjoint_map_assoc, Category.id_comp]

end CategoryTheory

namespace CategoryTheory

variable {C : Type*} [Category* C] {A : Type*} [Category* A]
  [∀ a b : C, HasCoproductsOfShape (a ⟶ b) A]

/-- The left adjoint of evaluation at `X` preserves monomorphisms, if the coproducts indexed by the
morphisms out of `X` do. -/
instance preservesMonomorphisms_evaluationLeftAdjoint (X : C)
    [∀ Y : C, (colim (J := Discrete (X ⟶ Y)) (C := A)).PreservesMonomorphisms] :
    (evaluationLeftAdjoint A X).PreservesMonomorphisms where
  preserves {U V} f _ :=
    have (Y : C) : Mono (((evaluationLeftAdjoint A X).map f).app Y) := by
      have h : ((evaluationLeftAdjoint A X).map f).app Y =
          Limits.Sigma.map (fun _ : X ⟶ Y ↦ f) := by
        refine evaluationLeftAdjoint_hom_ext (X := U) (a := X) (t := Y) ?_
        intro g
        rw [ιEvaluationLeftAdjoint_map_app, ιEvaluationLeftAdjoint_eq, ιEvaluationLeftAdjoint_eq]
        exact (Limits.Sigma.ι_map (fun _ : X ⟶ Y ↦ f) g).symm
      rw [h]
      exact inferInstanceAs (Mono (Limits.Sigma.map (fun _ : X ⟶ Y ↦ f)))
    NatTrans.mono_of_mono_app _

end CategoryTheory
