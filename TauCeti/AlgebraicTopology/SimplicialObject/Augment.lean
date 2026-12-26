/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import Mathlib.CategoryTheory.ConcreteCategory.Basic
import Mathlib.Tactic.FinCases

/-!
# Augmentations of simplicial objects

An augmentation of a simplicial object `X` to an object `Y` is a morphism `f : X₀ ⟶ Y` for which
all the composites `Xᵢ ⟶ X₀ ⟶ Y` with the vertex maps agree; this is the hypothesis of
`CategoryTheory.SimplicialObject.augment`. It suffices that `f` coequalizes the two faces
`X₁ ⟶ X₀`, since any two vertices of a simplex are the ends of an edge.

An augmentation to `Y` is also a morphism to the constant simplicial object on `Y`, whose faces and
degeneracies are identities.

In a concrete category, an augmentation which is surjective in degree zero is surjective in every
degree.

## Main results

* `CategoryTheory.SimplicialObject.const_obj_δ`, `CategoryTheory.SimplicialObject.const_obj_σ`: the
  faces and the degeneracies of a constant simplicial object are the identity.
* `CategoryTheory.SimplicialObject.map_op_comp_eq_of_δ_comp_eq`: the hypothesis of
  `CategoryTheory.SimplicialObject.augment` from `X.δ 0 ≫ f = X.δ 1 ≫ f`.
* `CategoryTheory.SimplicialObject.Augmented.hom_app_surjective`: if `X₀ ⟶ X₋₁` is surjective, then
  so is `Xₙ ⟶ X₋₁` for every `n`.
-/

public section

open CategoryTheory Opposite
open scoped Simplicial

namespace CategoryTheory.SimplicialObject

/-- The faces of a constant simplicial object are the identity. -/
@[simp]
lemma const_obj_δ {C : Type*} [Category* C] (Y : C) {n : ℕ} (i : Fin (n + 2)) :
    ((SimplicialObject.const C).obj Y).δ i = 𝟙 Y := by
  rw [δ_def, Functor.const_obj_map]

/-- The degeneracies of a constant simplicial object are the identity. -/
@[simp]
lemma const_obj_σ {C : Type*} [Category* C] (Y : C) {n : ℕ} (i : Fin (n + 1)) :
    ((SimplicialObject.const C).obj Y).σ i = 𝟙 Y := by
  rw [σ_def, Functor.const_obj_map]

/-- If `f : X₀ ⟶ Y` coequalizes the two faces `X₁ ⟶ X₀` of a simplicial object, its composites
with all the vertex maps `Xᵢ ⟶ X₀` agree, so `f` defines an augmentation
(`CategoryTheory.SimplicialObject.augment`). -/
theorem map_op_comp_eq_of_δ_comp_eq {C : Type*} [Category* C]
    (X : SimplicialObject C) {Y : C} {f : X _⦋0⦌ ⟶ Y} (h : X.δ 0 ≫ f = X.δ 1 ≫ f)
    (i : SimplexCategory) (g₁ g₂ : ⦋0⦌ ⟶ i) : X.map g₁.op ≫ f = X.map g₂.op ≫ f := by
  induction i using SimplexCategory.rec with | _ n
  have key (a b : Fin (n + 1)) (hab : a ≤ b) :
      X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ a).op ≫ f =
        X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ b).op ≫ f := by
    have ha : SimplexCategory.const ⦋0⦌ ⦋n⦌ a =
        SimplexCategory.δ 1 ≫ SimplexCategory.mkOfLe a b hab := by
      ext x; fin_cases x; rfl
    have hb : SimplexCategory.const ⦋0⦌ ⦋n⦌ b =
        SimplexCategory.δ 0 ≫ SimplexCategory.mkOfLe a b hab := by
      ext x; fin_cases x; rfl
    rw [ha, hb, op_comp, op_comp, X.map_comp, X.map_comp, Category.assoc, Category.assoc]
    exact congrArg (X.map (SimplexCategory.mkOfLe a b hab).op ≫ ·) h.symm
  rw [SimplexCategory.eq_const_of_zero g₁, SimplexCategory.eq_const_of_zero g₂]
  rcases le_total (g₁.toOrderHom 0) (g₂.toOrderHom 0) with h | h
  · exact key _ _ h
  · exact (key _ _ h).symm

/-- If the augmentation `X₀ ⟶ X₋₁` of an augmented simplicial object of a concrete category is
surjective, then so is `Xₙ ⟶ X₋₁` for every `n`. -/
theorem Augmented.hom_app_surjective {C : Type*} [Category* C] {FC : C → C → Type*}
    {CC : C → Type*} [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory C FC]
    {X : Augmented C} (h : Function.Surjective (X.hom.app (op ⦋0⦌))) (n : SimplexCategoryᵒᵖ) :
    Function.Surjective (X.hom.app n) := fun b ↦
  have ⟨x, hx⟩ := h b
  let θ : op ⦋0⦌ ⟶ n := (SimplexCategory.isTerminalZero.from n.unop).op
  ⟨X.left.map θ x, (ConcreteCategory.comp_apply ..).symm.trans <|
    (ConcreteCategory.congr_hom ((X.hom.naturality θ).trans (Category.comp_id _)) x).trans hx⟩

end CategoryTheory.SimplicialObject
