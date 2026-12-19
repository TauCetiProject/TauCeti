/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import Mathlib.CategoryTheory.Monoidal.Action.Basic
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Coherence and triangle identities for monoidal left actions

An exact pairing in a monoidal category induces an adjunction between the corresponding
left-action functors on any acted-on category. Its unit and counit are the acted-on
coevaluation and evaluation, with the action unitors and associators.
-/

public section

open CategoryTheory MonoidalCategory
open scoped MonoidalLeftAction

namespace CategoryTheory.MonoidalCategory.MonoidalLeftAction

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [MonoidalLeftAction C M]

/-- Right action on a morphism commutes with the action associator. -/
@[reassoc] theorem actionAssocIso_hom_actionHomRight (X Y : C) {m n : M} (f : m ⟶ n) :
    (αₗ X Y m).hom ≫ X ⊴ₗ Y ⊴ₗ f = (X ⊗ Y) ⊴ₗ f ≫ (αₗ X Y n).hom := by
  simp only [tensor_actionHomRight, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Right action on a morphism commutes with the inverse action associator. -/
@[reassoc] theorem actionAssocIso_inv_actionHomRight (X Y : C) {m n : M} (f : m ⟶ n) :
    X ⊴ₗ Y ⊴ₗ f ≫ (αₗ X Y n).inv = (αₗ X Y m).inv ≫ (X ⊗ Y) ⊴ₗ f := by
  simp only [tensor_actionHomRight, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

/-- The action pentagon with the first and last associators inverted. -/
@[reassoc] theorem actionAssociator_hom_inv (X Y Z : C) (m : M) :
    (αₗ (X ⊗ Y) Z m).inv ≫ (α_ X Y Z).hom ⊵ₗ m ≫ (αₗ X (Y ⊗ Z) m).hom =
      (αₗ X Y (Z ⊙ₗ m)).hom ≫ X ⊴ₗ (αₗ Y Z m).inv := by
  apply (cancel_mono (X ⊴ₗ (αₗ Y Z m).hom)).mp
  simp only [Category.assoc, ← actionHomRight_comp, Iso.inv_hom_id,
    actionHomRight_id, Category.comp_id]
  rw [associator_actionHom]
  simp only [Iso.inv_hom_id_assoc]

/-- The inverse form of the action pentagon. -/
@[reassoc] theorem actionAssociator_inv_hom (X Y Z : C) (m : M) :
    (αₗ X (Y ⊗ Z) m).inv ≫ (α_ X Y Z).inv ⊵ₗ m ≫ (αₗ (X ⊗ Y) Z m).hom =
      X ⊴ₗ (αₗ Y Z m).hom ≫ (αₗ X Y (Z ⊙ₗ m)).inv := by
  simpa using (IsIso.inv_eq_inv.mpr (actionAssociator_hom_inv X Y Z m))

/-- The inverse tensor left unitor acts through the inverse action unitor. -/
@[reassoc] theorem actionLeftUnitor_inv (X : C) (m : M) :
    (λ_ X).inv ⊵ₗ m = (λₗ (X ⊙ₗ m)).inv ≫ (αₗ (𝟙_ C) X m).inv := by
  simpa only [inv_actionHomLeft, IsIso.Iso.inv_hom, IsIso.inv_comp] using
    (IsIso.inv_eq_inv.mpr (leftUnitor_actionHom X m))

/-- The inverse tensor right unitor acts through the inverse action unitor. -/
@[reassoc] theorem actionRightUnitor_inv (X : C) (m : M) :
    (ρ_ X).inv ⊵ₗ m = X ⊴ₗ (λₗ m).inv ≫ (αₗ X (𝟙_ C) m).inv := by
  simpa only [inv_actionHomLeft, inv_actionHomRight, IsIso.Iso.inv_hom, IsIso.inv_comp] using
    (IsIso.inv_eq_inv.mpr (rightUnitor_actionHom X m))

variable (X Y : C) [ExactPairing X Y]

/-- Acting by an exact pairing satisfies the evaluation-coevaluation triangle. -/
@[reassoc] theorem action_evaluation_coevaluation (m : M) :
    η_ X Y ⊵ₗ (X ⊙ₗ m) ≫ (αₗ X Y (X ⊙ₗ m)).hom ≫
      X ⊴ₗ (αₗ Y X m).inv ≫ X ⊴ₗ ε_ X Y ⊵ₗ m =
        (λₗ (X ⊙ₗ m)).hom ≫ X ⊴ₗ (λₗ m).inv := by
  have h := congrArg (fun f => f ⊵ₗ m) (ExactPairing.evaluation_coevaluation X Y)
  simp only [comp_actionHomLeft, Category.assoc, whiskerRight_actionHomLeft,
    whiskerLeft_actionHomLeft, leftUnitor_actionHom, actionRightUnitor_inv] at h
  rw [reassoc_of% (actionAssociator_hom_inv X Y X m)] at h
  have h' := (cancel_mono (αₗ X (𝟙_ C) m).inv).mp (by
    simpa only [← Category.assoc] using h)
  exact (cancel_epi (αₗ (𝟙_ C) X m).hom).mp (by
    simpa only [Category.assoc] using h')

/-- Acting by an exact pairing satisfies the coevaluation-evaluation triangle. -/
@[reassoc] theorem action_coevaluation_evaluation (m : M) :
    Y ⊴ₗ η_ X Y ⊵ₗ m ≫ Y ⊴ₗ (αₗ X Y m).hom ≫
      (αₗ Y X (Y ⊙ₗ m)).inv ≫ ε_ X Y ⊵ₗ (Y ⊙ₗ m) =
        Y ⊴ₗ (λₗ m).hom ≫ (λₗ (Y ⊙ₗ m)).inv := by
  have h := congrArg (fun f => f ⊵ₗ m) (ExactPairing.coevaluation_evaluation X Y)
  simp only [comp_actionHomLeft, Category.assoc, whiskerLeft_actionHomLeft,
    whiskerRight_actionHomLeft, rightUnitor_actionHom, actionLeftUnitor_inv] at h
  rw [reassoc_of% (actionAssociator_inv_hom Y X Y m)] at h
  have h' := (cancel_mono (αₗ (𝟙_ C) Y m).inv).mp (by
    simpa only [← Category.assoc] using h)
  exact (cancel_epi (αₗ Y (𝟙_ C) m).hom).mp (by
    simpa only [Category.assoc] using h')

end CategoryTheory.MonoidalCategory.MonoidalLeftAction
