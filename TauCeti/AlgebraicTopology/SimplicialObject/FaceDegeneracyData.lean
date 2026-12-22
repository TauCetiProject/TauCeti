/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import TauCeti.AlgebraicTopology.SimplexCategory.GeneratorsRelations

/-!
# Simplicial objects from faces and degeneracies

A simplicial object in a category `C` is determined by its terms `Xₙ`, its faces
`δᵢ : Xₙ₊₁ ⟶ Xₙ` and its degeneracies `σᵢ : Xₙ ⟶ Xₙ₊₁`, and any such maps satisfying the five
simplicial identities come from a simplicial object. This file packages the identities as a
structure and constructs the simplicial object from it, through the presentation
`SimplexCategoryGenRel` of the simplex category. Likewise a family
of maps commuting with the faces and the degeneracies is a morphism of simplicial objects.

## Main definitions

* `CategoryTheory.SimplicialObject.FaceDegeneracyData`: faces and degeneracies satisfying the
  simplicial identities.
* `CategoryTheory.SimplicialObject.FaceDegeneracyData.toSimplicialObject`: the simplicial object
  with these faces and degeneracies.
* `CategoryTheory.SimplicialObject.homOfFaceDegeneracy`: the morphism of simplicial objects with
  given components commuting with the faces and the degeneracies.
-/

public section

open CategoryTheory Opposite
open scoped Simplicial

universe v u

namespace CategoryTheory.SimplicialObject

variable {C : Type u} [Category.{v} C]

variable (C) in
/-- Objects `obj n`, faces `δ i : obj (n + 1) ⟶ obj n` and degeneracies
`σ i : obj n ⟶ obj (n + 1)` satisfying the simplicial identities. -/
structure FaceDegeneracyData where
  /-- The object of `n`-simplices. -/
  obj : ℕ → C
  /-- The `i`-th face. -/
  δ {n : ℕ} (i : Fin (n + 2)) : obj (n + 1) ⟶ obj n
  /-- The `i`-th degeneracy. -/
  σ {n : ℕ} (i : Fin (n + 1)) : obj n ⟶ obj (n + 1)
  /-- The first simplicial identity. -/
  δ_comp_δ {n : ℕ} {i j : Fin (n + 2)} (H : i ≤ j) : δ j.succ ≫ δ i = δ i.castSucc ≫ δ j
  /-- The second simplicial identity. -/
  δ_comp_σ_of_le {n : ℕ} {i : Fin (n + 2)} {j : Fin (n + 1)} (H : i ≤ j.castSucc) :
    σ j.succ ≫ δ i.castSucc = δ i ≫ σ j
  /-- The first part of the third simplicial identity. -/
  δ_comp_σ_self {n : ℕ} (i : Fin (n + 1)) : σ i ≫ δ i.castSucc = 𝟙 _
  /-- The second part of the third simplicial identity. -/
  δ_comp_σ_succ {n : ℕ} (i : Fin (n + 1)) : σ i ≫ δ i.succ = 𝟙 _
  /-- The fourth simplicial identity. -/
  δ_comp_σ_of_gt {n : ℕ} {i : Fin (n + 2)} {j : Fin (n + 1)} (H : j.castSucc < i) :
    σ j.castSucc ≫ δ i.succ = δ i ≫ σ j
  /-- The fifth simplicial identity. -/
  σ_comp_σ {n : ℕ} {i j : Fin (n + 1)} (H : i ≤ j) : σ j ≫ σ i.castSucc = σ i ≫ σ j.succ

namespace FaceDegeneracyData

variable (D : FaceDegeneracyData C)

/-- The faces and degeneracies on the generating quiver of the simplex category. -/
-- Exposed, like `toSimplicialObject`, so that the terms of the simplicial object compute.
@[expose] def quiverMap : FreeSimplexQuiver ⥤q Cᵒᵖ where
  obj n := op (D.obj n.len)
  map f := match f with
    | .δ i => (D.δ i).op
    | .σ i => (D.σ i).op

private lemma lift_map_of {a b : FreeSimplexQuiver} (f : a ⟶ b) :
    (Paths.lift D.quiverMap).map ((Paths.of _).map f) = D.quiverMap.map f :=
  Paths.lift_toPath _ f

private lemma lift_respects : ∀ ⦃a b : Paths FreeSimplexQuiver⦄ (f g : a ⟶ b),
    FreeSimplexQuiver.homRel f g →
      (Paths.lift D.quiverMap).map f = (Paths.lift D.quiverMap).map g := by
  intro _ _ _ _ h
  cases h
  all_goals simp only [Functor.map_comp, Functor.map_id, lift_map_of]
  all_goals apply Quiver.Hom.unop_inj
  case δ_comp_δ H => exact D.δ_comp_δ H
  case δ_comp_σ_of_le H => exact D.δ_comp_σ_of_le H
  case δ_comp_σ_self => exact D.δ_comp_σ_self _
  case δ_comp_σ_succ => exact D.δ_comp_σ_succ _
  case δ_comp_σ_of_gt H => exact D.δ_comp_σ_of_gt H
  case σ_comp_σ H => exact D.σ_comp_σ H

/-- The simplicial object with the given faces and degeneracies. -/
@[expose] noncomputable def toSimplicialObject : SimplicialObject C :=
  (SimplexCategoryGenRel.fromSimplexCategory ⋙
    CategoryTheory.Quotient.lift _ (Paths.lift D.quiverMap) (by exact D.lift_respects)).leftOp

@[simp]
lemma toSimplicialObject_obj (n : ℕ) : D.toSimplicialObject _⦋n⦌ = D.obj n :=
  (rfl)

private lemma presentation_map {a b : FreeSimplexQuiver} (f : a ⟶ b) :
    (CategoryTheory.Quotient.lift _ (Paths.lift D.quiverMap) D.lift_respects).map
      ((CategoryTheory.Quotient.functor _).map ((Paths.of _).map f)) = D.quiverMap.map f :=
  (CategoryTheory.Quotient.lift_map_functor_map ..).trans (D.lift_map_of f)

/-- The faces of the simplicial object are the given ones. -/
@[simp]
lemma toSimplicialObject_δ {n : ℕ} (i : Fin (n + 2)) : D.toSimplicialObject.δ i = D.δ i :=
  -- `X.δ i` unfolds to the unopposite of the lifted presentation applied to
  -- `fromSimplexCategory.map (SimplexCategory.δ i)`, which is the generator `δ i`.
  congrArg Quiver.Hom.unop <| (congrArg (CategoryTheory.Quotient.lift _
      (Paths.lift D.quiverMap) D.lift_respects).map
    (SimplexCategoryGenRel.fromSimplexCategory_map_δ i)).trans
    (D.presentation_map (FreeSimplexQuiver.δ i))

/-- The degeneracies of the simplicial object are the given ones. -/
@[simp]
lemma toSimplicialObject_σ {n : ℕ} (i : Fin (n + 1)) : D.toSimplicialObject.σ i = D.σ i :=
  -- As for the faces, through the generator `σ i`.
  congrArg Quiver.Hom.unop <| (congrArg (CategoryTheory.Quotient.lift _
      (Paths.lift D.quiverMap) D.lift_respects).map
    (SimplexCategoryGenRel.fromSimplexCategory_map_σ i)).trans
    (D.presentation_map (FreeSimplexQuiver.σ i))

end FaceDegeneracyData

variable {X Y : SimplicialObject C}

/-- A family of maps commuting with the faces and the degeneracies is a **morphism of simplicial
objects**. -/
@[expose] def homOfFaceDegeneracy (f : ∀ n : ℕ, X _⦋n⦌ ⟶ Y _⦋n⦌)
    (hδ : ∀ {n : ℕ} (i : Fin (n + 2)), X.δ i ≫ f n = f (n + 1) ≫ Y.δ i)
    (hσ : ∀ {n : ℕ} (i : Fin (n + 1)), X.σ i ≫ f (n + 1) = f n ≫ Y.σ i) : X ⟶ Y where
  app m := f m.unop.len
  naturality a b g := by
    let W : MorphismProperty SimplexCategory := fun x y g ↦
      X.map g.op ≫ f x.len = f y.len ≫ Y.map g.op
    have : W.IsMultiplicative :=
      { id_mem x := by
          dsimp only [W]
          rw [op_id, X.map_id, Y.map_id]
          exact (Category.id_comp _).trans (Category.comp_id _).symm
        comp_mem g g' hg hg' := by
          dsimp only [W] at hg hg' ⊢
          rw [op_comp, X.map_comp, Y.map_comp, Category.assoc, hg, ← Category.assoc, hg',
            Category.assoc] }
    have hW := SimplexCategory.morphismProperty_eq_top W (fun i ↦ hδ i) (fun i ↦ hσ i)
    exact (hW ▸ trivial : W g.unop)

@[simp]
lemma homOfFaceDegeneracy_app (f : ∀ n : ℕ, X _⦋n⦌ ⟶ Y _⦋n⦌)
    (hδ : ∀ {n : ℕ} (i : Fin (n + 2)), X.δ i ≫ f n = f (n + 1) ≫ Y.δ i)
    (hσ : ∀ {n : ℕ} (i : Fin (n + 1)), X.σ i ≫ f (n + 1) = f n ≫ Y.σ i) (n : ℕ) :
    (homOfFaceDegeneracy f hδ hσ).app (op ⦋n⦌) = f n :=
  (rfl)

end CategoryTheory.SimplicialObject
