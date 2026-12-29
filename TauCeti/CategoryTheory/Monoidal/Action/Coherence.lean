/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module
/- AI assistance: aided by Muse Spark, Codex, Claude -/

public import Mathlib.CategoryTheory.Monoidal.Action.End
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Coherence and triangle identities for monoidal left actions

This file reuses Mathlib action associator naturality and proves inverse pentagon identities,
inverse unitor
formulas and the evaluation-coevaluation triangle identities under a monoidal left action.
-/

public section

open CategoryTheory MonoidalCategory
open scoped MonoidalLeftAction

namespace CategoryTheory.MonoidalCategory.MonoidalLeftAction

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [MonoidalLeftAction C M]

/-- The action associator identifies tensoring before the action with acting afterwards. -/
noncomputable def actionTensorLeftIso (m : M) (Y : C) :
    tensorLeft Y ⋙ actionRight C m ≅ actionRight C m ⋙ actionLeft M Y :=
  NatIso.ofComponents (fun T => αₗ Y T m) (fun {T T'} f => by
    -- Expand the two composed functor maps to action-associator naturality.
    change (Y ◁ f) ⊵ₗ m ≫ (αₗ Y T' m).hom =
      (αₗ Y T m).hom ≫ Y ⊴ₗ f ⊵ₗ m
    simp only [whiskerLeft_actionHomLeft, Category.assoc, Iso.inv_hom_id, Category.comp_id])

/-- The action/tensor comparison has the action associator as its component. -/
@[simp] theorem actionTensorLeftIso_hom_app (m : M) (Y T : C) :
    (actionTensorLeftIso m Y).hom.app T = (αₗ Y T m).hom := by
  simp only [actionTensorLeftIso]
  rfl

/-- The inverse action/tensor comparison has the inverse action associator as its component. -/
@[simp] theorem actionTensorLeftIso_inv_app (m : M) (Y T : C) :
    (actionTensorLeftIso m Y).inv.app T = (αₗ Y T m).inv := by
  simp only [actionTensorLeftIso]
  rfl



/-- The action pentagon with the first and last associators inverted. -/
@[reassoc] theorem associator_actionHom_hom_inv (X Y Z : C) (m : M) :
    (αₗ (X ⊗ Y) Z m).inv ≫ (α_ X Y Z).hom ⊵ₗ m ≫ (αₗ X (Y ⊗ Z) m).hom =
      (αₗ X Y (Z ⊙ₗ m)).hom ≫ X ⊴ₗ (αₗ Y Z m).inv := by
  apply (cancel_mono (X ⊴ₗ (αₗ Y Z m).hom)).mp
  simp only [Category.assoc, ← actionHomRight_comp, Iso.inv_hom_id,
    actionHomRight_id, Category.comp_id]
  rw [associator_actionHom]
  simp only [Iso.inv_hom_id_assoc]

/-- The inverse form of the action pentagon. -/
@[reassoc] theorem associator_actionHom_inv_hom (X Y Z : C) (m : M) :
    (αₗ X (Y ⊗ Z) m).inv ≫ (α_ X Y Z).inv ⊵ₗ m ≫ (αₗ (X ⊗ Y) Z m).hom =
      X ⊴ₗ (αₗ Y Z m).hom ≫ (αₗ X Y (Z ⊙ₗ m)).inv := by
  simpa using (IsIso.inv_eq_inv.mpr (associator_actionHom_hom_inv X Y Z m))

/-- Acting by `X` on the action of a morphism `f` is the action of the whiskered morphism
`X ◁ f`, up to the action associators. -/
@[reassoc] theorem actionHomRight_actionHomLeft (X : C) {Y Z : C} (f : Y ⟶ Z) (m : M) :
    X ⊴ₗ f ⊵ₗ m = (αₗ X Y m).inv ≫ (X ◁ f) ⊵ₗ m ≫ (αₗ X Z m).hom := by
  simp

/-- Naturality of a natural transformation, acted on by `c`. -/
@[reassoc]
theorem actionHomRight_naturality (c : C) {D : Type*} [Category* D] {F G : D ⥤ M}
    (τ : F ⟶ G) {m m' : D} (g : m ⟶ m') : c ⊴ₗ F.map g ≫ c ⊴ₗ τ.app m' =
      c ⊴ₗ τ.app m ≫ c ⊴ₗ G.map g :=
  NatTrans.naturality_map τ g (actionLeft M c)

/-- The interchange law of the action, acted on by `c`. -/
@[reassoc]
theorem actionHomRight_action_exchange (c : C) {w x : C} {y z : M} (f : w ⟶ x) (g : y ⟶ z) :
    c ⊴ₗ w ⊴ₗ g ≫ c ⊴ₗ f ⊵ₗ z = c ⊴ₗ f ⊵ₗ y ≫ c ⊴ₗ x ⊴ₗ g :=
  (map_of% action_exchange f g) (actionLeft M c)

/-- The inverse tensor left unitor acts through the inverse action unitor. -/
@[reassoc] theorem leftUnitor_inv_actionHom (X : C) (m : M) :
    (λ_ X).inv ⊵ₗ m = (λₗ (X ⊙ₗ m)).inv ≫ (αₗ (𝟙_ C) X m).inv := by
  simpa only [inv_actionHomLeft, IsIso.Iso.inv_hom, IsIso.inv_comp] using
    (IsIso.inv_eq_inv.mpr (leftUnitor_actionHom X m))

/-- The inverse tensor right unitor acts through the inverse action unitor. -/
@[reassoc] theorem rightUnitor_inv_actionHom (X : C) (m : M) :
    (ρ_ X).inv ⊵ₗ m = X ⊴ₗ (λₗ m).inv ≫ (αₗ X (𝟙_ C) m).inv := by
  simpa only [inv_actionHomLeft, inv_actionHomRight, IsIso.Iso.inv_hom, IsIso.inv_comp] using
    (IsIso.inv_eq_inv.mpr (rightUnitor_actionHom X m))

variable (X Y : C) [ExactPairing X Y]

/-- Acting by an exact pairing satisfies the evaluation-coevaluation triangle. -/
@[reassoc] theorem evaluation_coevaluation_actionHom (m : M) :
    η_ X Y ⊵ₗ (X ⊙ₗ m) ≫ (αₗ X Y (X ⊙ₗ m)).hom ≫
      X ⊴ₗ (αₗ Y X m).inv ≫ X ⊴ₗ ε_ X Y ⊵ₗ m =
        (λₗ (X ⊙ₗ m)).hom ≫ X ⊴ₗ (λₗ m).inv := by
  have h := congrArg (fun f => f ⊵ₗ m) (ExactPairing.evaluation_coevaluation X Y)
  simp only [comp_actionHomLeft, Category.assoc, whiskerRight_actionHomLeft,
    whiskerLeft_actionHomLeft, leftUnitor_actionHom, rightUnitor_inv_actionHom] at h
  rw [reassoc_of% (associator_actionHom_hom_inv X Y X m)] at h
  have h' := (cancel_mono (αₗ X (𝟙_ C) m).inv).mp (by
    simpa only [← Category.assoc] using h)
  exact (cancel_epi (αₗ (𝟙_ C) X m).hom).mp (by
    simpa only [Category.assoc] using h')

/-- Acting by an exact pairing satisfies the coevaluation-evaluation triangle. -/
@[reassoc] theorem coevaluation_evaluation_actionHom (m : M) :
    Y ⊴ₗ η_ X Y ⊵ₗ m ≫ Y ⊴ₗ (αₗ X Y m).hom ≫
      (αₗ Y X (Y ⊙ₗ m)).inv ≫ ε_ X Y ⊵ₗ (Y ⊙ₗ m) =
        Y ⊴ₗ (λₗ m).hom ≫ (λₗ (Y ⊙ₗ m)).inv := by
  have h := congrArg (fun f => f ⊵ₗ m) (ExactPairing.coevaluation_evaluation X Y)
  simp only [comp_actionHomLeft, Category.assoc, whiskerLeft_actionHomLeft,
    whiskerRight_actionHomLeft, rightUnitor_actionHom, leftUnitor_inv_actionHom] at h
  rw [reassoc_of% (associator_actionHom_inv_hom Y X Y m)] at h
  have h' := (cancel_mono (αₗ (𝟙_ C) Y m).inv).mp (by
    simpa only [← Category.assoc] using h)
  exact (cancel_epi (αₗ Y (𝟙_ C) m).hom).mp (by
    simpa only [Category.assoc] using h')

end CategoryTheory.MonoidalCategory.MonoidalLeftAction

namespace CategoryTheory.Functor
open MonoidalCategory
open scoped MonoidalLeftAction
universe v₁ v₂ v₃ u₁ u₂ u₃
variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [MonoidalLeftAction C M]
  {A : Type u₃} [Category.{v₃} A] [MonoidalCategory A]

/-- An oplax tensor comparison followed by the action associator is jointly natural. -/
theorem restrictedActionTensor_naturality (F : A ⥤ C) [F.OplaxMonoidal]
    {a a₁ b b₁ : A} {m m₁ : M} (f : a ⟶ a₁) (g : b ⟶ b₁) (τ : m ⟶ m₁) :
    (F.map (f ⊗ₘ g) ⊙ₗₘ τ) ≫
      OplaxMonoidal.δ F a₁ b₁ ⊵ₗ m₁ ≫
        (αₗ (F.obj a₁) (F.obj b₁) m₁).hom =
    OplaxMonoidal.δ F a b ⊵ₗ m ≫ (αₗ (F.obj a) (F.obj b) m).hom ≫
      (F.map f ⊙ₗₘ (F.map g ⊙ₗₘ τ)) := by
  calc
    _ = ((F.map (f ⊗ₘ g) ≫ OplaxMonoidal.δ F a₁ b₁) ⊙ₗₘ τ) ≫
        (αₗ (F.obj a₁) (F.obj b₁) m₁).hom := by
      simpa only [Category.comp_id, MonoidalLeftAction.actionHom_id, Category.assoc] using
        (congrArg (fun k => k ≫ (αₗ (F.obj a₁) (F.obj b₁) m₁).hom)
          (MonoidalLeftAction.actionHom_comp (F.map (f ⊗ₘ g))
            (OplaxMonoidal.δ F a₁ b₁) τ (𝟙 m₁))).symm
    _ = ((OplaxMonoidal.δ F a b ≫ (F.map f ⊗ₘ F.map g)) ⊙ₗₘ τ) ≫
        (αₗ (F.obj a₁) (F.obj b₁) m₁).hom := by
      rw [← OplaxMonoidal.δ_natural F f g]
    _ = OplaxMonoidal.δ F a b ⊵ₗ m ≫
        (((F.map f ⊗ₘ F.map g) ⊙ₗₘ τ) ≫
          (αₗ (F.obj a₁) (F.obj b₁) m₁).hom) := by
      simpa only [Category.id_comp, MonoidalLeftAction.actionHom_id, Category.assoc] using
        congrArg (fun k => k ≫ (αₗ (F.obj a₁) (F.obj b₁) m₁).hom)
          (MonoidalLeftAction.actionHom_comp (OplaxMonoidal.δ F a b)
            (F.map f ⊗ₘ F.map g) (𝟙 m) τ)
    _ = _ := by rw [MonoidalLeftAction.actionAssocIso_hom_naturality]

end CategoryTheory.Functor
