/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Prod
public import TauCeti.CategoryTheory.Monoidal.Rigid.Functor

/-!
# Duals in product monoidal categories

Exact pairings and the resulting rigidity structures are constructed componentwise. The two
monoidal projections recover the original pairings and compute mates componentwise.
-/

public section

universe v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory

namespace CategoryTheory

variable {C₁ : Type u₁} [Category.{v₁} C₁] [MonoidalCategory C₁]
variable {C₂ : Type u₂} [Category.{v₂} C₂] [MonoidalCategory C₂]

namespace ExactPairing

/-- The componentwise exact pairing in a product monoidal category. -/
@[expose, instance_reducible, instance]
def prod {X₁ Y₁ : C₁} {X₂ Y₂ : C₂} [ExactPairing X₁ Y₁] [ExactPairing X₂ Y₂] :
    ExactPairing (X₁, X₂) (Y₁, Y₂) where
  coevaluation' := Prod.mkHom (η_ X₁ Y₁) (η_ X₂ Y₂)
  evaluation' := Prod.mkHom (ε_ X₁ Y₁) (ε_ X₂ Y₂)
  coevaluation_evaluation' := by
    ext <;> simp
  evaluation_coevaluation' := by
    ext <;> simp

@[simp] theorem prod_coevaluation {X₁ Y₁ : C₁} {X₂ Y₂ : C₂}
    [ExactPairing X₁ Y₁] [ExactPairing X₂ Y₂] :
    @coevaluation (C₁ × C₂) _ _ (X₁, X₂) (Y₁, Y₂) prod =
      Prod.mkHom (η_ X₁ Y₁) (η_ X₂ Y₂) := rfl

@[simp] theorem prod_evaluation {X₁ Y₁ : C₁} {X₂ Y₂ : C₂}
    [ExactPairing X₁ Y₁] [ExactPairing X₂ Y₂] :
    @evaluation (C₁ × C₂) _ _ (X₁, X₂) (Y₁, Y₂) prod =
      Prod.mkHom (ε_ X₁ Y₁) (ε_ X₂ Y₂) := rfl

end ExactPairing

instance hasRightDualProd (X : C₁ × C₂) [HasRightDual X.1] [HasRightDual X.2] :
    HasRightDual X where
  rightDual := (X.1ᘁ, X.2ᘁ)
  exact := ExactPairing.prod

instance hasLeftDualProd (X : C₁ × C₂) [HasLeftDual X.1] [HasLeftDual X.2] :
    HasLeftDual X where
  leftDual := (ᘁX.1, ᘁX.2)
  exact := ExactPairing.prod

instance rightRigidCategoryProd [RightRigidCategory C₁] [RightRigidCategory C₂] :
    RightRigidCategory (C₁ × C₂) where
  rightDual _ := inferInstance

instance leftRigidCategoryProd [LeftRigidCategory C₁] [LeftRigidCategory C₂] :
    LeftRigidCategory (C₁ × C₂) where
  leftDual _ := inferInstance

instance rigidCategoryProd [RigidCategory C₁] [RigidCategory C₂] : RigidCategory (C₁ × C₂) where

/-- The first projection carries a componentwise exact pairing to its first component. -/
@[simp] theorem Prod.fst_mapExactPairing_eq {X₁ Y₁ : C₁} {X₂ Y₂ : C₂}
    [p₁ : ExactPairing X₁ Y₁] [p₂ : ExactPairing X₂ Y₂] :
    (Prod.fst C₁ C₂).mapExactPairing (X₁, X₂) (Y₁, Y₂) =
      (inferInstance : ExactPairing X₁ Y₁) := by
  apply ExactPairing.ext_of_evaluation_eq
  rw [Functor.mapExactPairing_evaluation, Prod.fst_μ, Prod.fst_η,
    ExactPairing.prod_evaluation]
  simp only [Prod.fst_map, Prod.fst_obj, Category.id_comp]
  simpa only using (Category.comp_id (ε_ X₁ Y₁))

/-- The second projection carries a componentwise exact pairing to its second component. -/
@[simp] theorem Prod.snd_mapExactPairing_eq {X₁ Y₁ : C₁} {X₂ Y₂ : C₂}
    [p₁ : ExactPairing X₁ Y₁] [p₂ : ExactPairing X₂ Y₂] :
    (Prod.snd C₁ C₂).mapExactPairing (X₁, X₂) (Y₁, Y₂) =
      (inferInstance : ExactPairing X₂ Y₂) := by
  apply ExactPairing.ext_of_evaluation_eq
  rw [Functor.mapExactPairing_evaluation, Prod.snd_μ, Prod.snd_η,
    ExactPairing.prod_evaluation]
  simp only [Prod.snd_map, Prod.snd_obj, Category.id_comp]
  simpa only using (Category.comp_id (ε_ X₂ Y₂))

/-- Right mates for componentwise pairings are computed componentwise. -/
@[simp] theorem ExactPairing.prod_rightMate {X₁ X₁' Y₁ Y₁' : C₁}
    {X₂ X₂' Y₂ Y₂' : C₂} [ExactPairing X₁ X₁'] [ExactPairing Y₁ Y₁']
    [ExactPairing X₂ X₂'] [ExactPairing Y₂ Y₂'] (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) :
    ExactPairing.rightMate (prod (X₁ := X₁) (Y₁ := X₁') (X₂ := X₂) (Y₂ := X₂'))
      (prod (X₁ := Y₁) (Y₁ := Y₁') (X₂ := Y₂) (Y₂ := Y₂')) (Prod.mkHom f₁ f₂) =
        Prod.mkHom (ExactPairing.rightMate inferInstance inferInstance f₁)
          (ExactPairing.rightMate inferInstance inferInstance f₂) := by
  ext
  · simpa using (Prod.fst C₁ C₂).map_rightMate
      (prod (X₁ := X₁) (Y₁ := X₁') (X₂ := X₂) (Y₂ := X₂'))
      (prod (X₁ := Y₁) (Y₁ := Y₁') (X₂ := Y₂) (Y₂ := Y₂')) (Prod.mkHom f₁ f₂)
  · simpa using (Prod.snd C₁ C₂).map_rightMate
      (prod (X₁ := X₁) (Y₁ := X₁') (X₂ := X₂) (Y₂ := X₂'))
      (prod (X₁ := Y₁) (Y₁ := Y₁') (X₂ := Y₂) (Y₂ := Y₂')) (Prod.mkHom f₁ f₂)

/-- Left mates for componentwise pairings are computed componentwise. -/
@[simp] theorem ExactPairing.prod_leftMate {X₁ X₁' Y₁ Y₁' : C₁}
    {X₂ X₂' Y₂ Y₂' : C₂} [ExactPairing X₁' X₁] [ExactPairing Y₁' Y₁]
    [ExactPairing X₂' X₂] [ExactPairing Y₂' Y₂] (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) :
    ExactPairing.leftMate (prod (X₁ := X₁') (Y₁ := X₁) (X₂ := X₂') (Y₂ := X₂))
      (prod (X₁ := Y₁') (Y₁ := Y₁) (X₂ := Y₂') (Y₂ := Y₂)) (Prod.mkHom f₁ f₂) =
        Prod.mkHom (ExactPairing.leftMate inferInstance inferInstance f₁)
          (ExactPairing.leftMate inferInstance inferInstance f₂) := by
  ext
  · simpa using (Prod.fst C₁ C₂).map_leftMate
      (prod (X₁ := X₁') (Y₁ := X₁) (X₂ := X₂') (Y₂ := X₂))
      (prod (X₁ := Y₁') (Y₁ := Y₁) (X₂ := Y₂') (Y₂ := Y₂)) (Prod.mkHom f₁ f₂)
  · simpa using (Prod.snd C₁ C₂).map_leftMate
      (prod (X₁ := X₁') (Y₁ := X₁) (X₂ := X₂') (Y₂ := X₂))
      (prod (X₁ := Y₁') (Y₁ := Y₁) (X₂ := Y₂') (Y₂ := Y₂)) (Prod.mkHom f₁ f₂)

end CategoryTheory
