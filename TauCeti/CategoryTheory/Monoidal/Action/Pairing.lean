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
# Dual pairs acting by adjoint functors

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

private theorem actionAssociator_hom_inv (X Y Z : C) (m : M) :
    (αₗ (X ⊗ Y) Z m).inv ≫ (α_ X Y Z).hom ⊵ₗ m ≫ (αₗ X (Y ⊗ Z) m).hom =
      (αₗ X Y (Z ⊙ₗ m)).hom ≫ X ⊴ₗ (αₗ Y Z m).inv := by
  apply (cancel_mono (X ⊴ₗ (αₗ Y Z m).hom)).mp
  simp only [Category.assoc, ← actionHomRight_comp, Iso.inv_hom_id,
    actionHomRight_id, Category.comp_id]
  rw [associator_actionHom]
  simp only [Iso.inv_hom_id_assoc]

private theorem actionAssociator_inv_hom (X Y Z : C) (m : M) :
    (αₗ X (Y ⊗ Z) m).inv ≫ (α_ X Y Z).inv ⊵ₗ m ≫ (αₗ (X ⊗ Y) Z m).hom =
      X ⊴ₗ (αₗ Y Z m).hom ≫ (αₗ X Y (Z ⊙ₗ m)).inv := by
  simpa using (IsIso.inv_eq_inv.mpr (actionAssociator_hom_inv X Y Z m))

private theorem actionLeftUnitor_inv (X : C) (m : M) :
    (λ_ X).inv ⊵ₗ m = (λₗ (X ⊙ₗ m)).inv ≫ (αₗ (𝟙_ C) X m).inv := by
  simpa only [inv_actionHomLeft, IsIso.Iso.inv_hom, IsIso.inv_comp] using
    (IsIso.inv_eq_inv.mpr (leftUnitor_actionHom X m))

private theorem actionRightUnitor_inv (X : C) (m : M) :
    (ρ_ X).inv ⊵ₗ m = X ⊴ₗ (λₗ m).inv ≫ (αₗ X (𝟙_ C) m).inv := by
  simpa only [inv_actionHomLeft, inv_actionHomRight, IsIso.Iso.inv_hom, IsIso.inv_comp] using
    (IsIso.inv_eq_inv.mpr (rightUnitor_actionHom X m))

variable (X Y : C) [ExactPairing X Y]

private theorem action_evaluation_coevaluation (m : M) :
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

private theorem action_coevaluation_evaluation (m : M) :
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

/-- The unit of the adjunction induced by an exact pairing acting on a category. -/
noncomputable def actionPairingUnit (m : M) : m ⟶ X ⊙ₗ Y ⊙ₗ m :=
  (λₗ m).inv ≫ η_ X Y ⊵ₗ m ≫ (αₗ X Y m).hom

/-- The counit of the adjunction induced by an exact pairing acting on a category. -/
noncomputable def actionPairingCounit (m : M) : Y ⊙ₗ X ⊙ₗ m ⟶ m :=
  (αₗ Y X m).inv ≫ ε_ X Y ⊵ₗ m ≫ (λₗ m).hom

/-- The unit and counit induced by an exact pairing satisfy the right triangle. -/
theorem actionPairing_right_triangle (m : M) :
    actionPairingUnit X Y (X ⊙ₗ m) ≫ X ⊴ₗ actionPairingCounit X Y m = 𝟙 _ := by
  simp only [actionPairingUnit, actionPairingCounit, actionHomRight_comp, Category.assoc]
  rw [reassoc_of% (action_evaluation_coevaluation X Y m)]
  simp only [← actionHomRight_comp, Iso.inv_hom_id,
    actionHomRight_id, Category.comp_id]

/-- The unit and counit induced by an exact pairing satisfy the left triangle. -/
theorem actionPairing_left_triangle (m : M) :
    Y ⊴ₗ actionPairingUnit X Y m ≫ actionPairingCounit X Y (Y ⊙ₗ m) = 𝟙 _ := by
  simp only [actionPairingUnit, actionPairingCounit, actionHomRight_comp, Category.assoc]
  rw [reassoc_of% (action_coevaluation_evaluation X Y m)]
  simp only [Iso.inv_hom_id, Category.comp_id]
  rw [← actionHomRight_comp, Iso.inv_hom_id, actionHomRight_id]

/-- The acted-on coevaluation is natural in the acted-on object. -/
@[reassoc] theorem actionPairingUnit_naturality {m n : M} (f : m ⟶ n) :
    f ≫ actionPairingUnit X Y n = actionPairingUnit X Y m ≫ X ⊴ₗ Y ⊴ₗ f := by
  have h : (X ⊗ Y) ⊴ₗ f ≫ (αₗ X Y n).hom =
      (αₗ X Y m).hom ≫ X ⊴ₗ Y ⊴ₗ f := by
    simpa only [tensorHom_id, id_whiskerRight, id_actionHom] using
      (actionAssocIso_hom_naturality (𝟙 X) (𝟙 Y) f)
  simp only [actionPairingUnit, Category.assoc]
  rw [← actionUnitIso_inv_naturality_assoc, action_exchange_assoc, h]

/-- The acted-on evaluation is natural in the acted-on object. -/
@[reassoc] theorem actionPairingCounit_naturality {m n : M} (f : m ⟶ n) :
    Y ⊴ₗ X ⊴ₗ f ≫ actionPairingCounit X Y n = actionPairingCounit X Y m ≫ f := by
  have h : Y ⊴ₗ X ⊴ₗ f ≫ (αₗ Y X n).inv =
      (αₗ Y X m).inv ≫ (Y ⊗ X) ⊴ₗ f := by
    simpa only [tensorHom_id, id_whiskerRight, id_actionHom] using
      (actionAssocIso_inv_naturality (𝟙 Y) (𝟙 X) f)
  simp only [actionPairingCounit, Category.assoc]
  rw [reassoc_of% h, action_exchange_assoc, ← actionUnitIso_hom_naturality]

/-- An exact pairing induces an adjunction on any category with a monoidal left action. -/
noncomputable def actionLeftAdjunction : actionLeft M Y ⊣ actionLeft M X where
  unit :=
    { app := actionPairingUnit X Y
      naturality := fun _ _ f => by
        change f ≫ actionPairingUnit X Y _ = actionPairingUnit X Y _ ≫ X ⊴ₗ Y ⊴ₗ f
        exact actionPairingUnit_naturality X Y f }
  counit :=
    { app := actionPairingCounit X Y
      naturality := fun _ _ f => by
        change Y ⊴ₗ X ⊴ₗ f ≫ actionPairingCounit X Y _ = actionPairingCounit X Y _ ≫ f
        exact actionPairingCounit_naturality X Y f }
  left_triangle_components := actionPairing_left_triangle X Y
  right_triangle_components := actionPairing_right_triangle X Y

/-- The induced adjunction has the acted-on coevaluation as its unit. -/
theorem actionLeftAdjunction_unit_app (m : M) :
    (actionLeftAdjunction (M := M) X Y).unit.app m = actionPairingUnit X Y m := by
  simp only [actionLeftAdjunction]
  rfl

/-- The induced adjunction has the acted-on evaluation as its counit. -/
theorem actionLeftAdjunction_counit_app (m : M) :
    (actionLeftAdjunction (M := M) X Y).counit.app m = actionPairingCounit X Y m := by
  simp only [actionLeftAdjunction]
  rfl

/-- The acted-on evaluation agrees with tensor evaluation after the action associators. -/
@[reassoc] theorem actionPairingCounit_tensor (A : C) (m : M) :
    Y ⊴ₗ (αₗ X A m).hom ≫ actionPairingCounit X Y (A ⊙ₗ m) =
      (αₗ Y (X ⊗ A) m).inv ≫
        ((α_ Y X A).inv ≫ ε_ X Y ▷ A ≫ (λ_ A).hom) ⊵ₗ m := by
  simp only [actionPairingCounit, comp_actionHomLeft, Category.assoc,
    whiskerRight_actionHomLeft, leftUnitor_actionHom, Iso.inv_hom_id_assoc]
  rw [reassoc_of% (actionAssociator_inv_hom Y X A m)]

end CategoryTheory.MonoidalCategory.MonoidalLeftAction
