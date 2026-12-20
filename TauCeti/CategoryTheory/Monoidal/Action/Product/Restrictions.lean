/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module
/- AI assistance: aided by Muse Spark, Codex, Claude -/
public import TauCeti.CategoryTheory.Monoidal.Action.Product.Commute.Coherence
public import TauCeti.CategoryTheory.Monoidal.Braided.Prod
public import Mathlib.CategoryTheory.Monoidal.Action.Opposites
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
/-! # Native restrictions of a product monoidal action

The first restriction uses `Prod.sectL` and the native left-action constructor
`actionOfMonoidalFunctorToEndofunctorMop`. The second uses `Prod.sectR` into the
monoidal opposite, followed by
`MonoidalRightAction.rightActionOfMonoidalOppositeLeftAction`. Both restrictions
reuse the native associator and unit comparisons.

The mixed pentagons and unit triangles below are inherited from the ordinary
product-action comparisons in `Product.Commute.Coherence`. The results concern
monoidal actions of ordinary product categories.
-/
public section
namespace CategoryTheory.MonoidalCategory.MonoidalLeftAction
open CategoryTheory MonoidalCategory
open scoped MonoidalLeftAction
universe v₁ v₂ v₃ u₁ u₂ u₃
variable (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C]
  (D : Type u₂) [Category.{v₂} D] [MonoidalCategory D]

variable (M : Type u₃) [Category.{v₃} M]
/-- Native left restriction through the first separated strong monoidal actor. -/
@[expose, instance_reducible] def productFirstLeftAction [MonoidalLeftAction (C × D) M] :
    MonoidalLeftAction C M :=
  actionOfMonoidalFunctorToEndofunctorMop
    (Prod.sectL C (𝟙_ D) ⋙ curriedActionMop (C × D) M)

attribute [local instance] endofunctorMonoidalCategory

variable [MonoidalLeftAction (C × Dᴹᵒᵖ) M]
/-- Native right D restriction of the opposite second product actor. -/
@[expose, instance_reducible] def productSecondRightAction : MonoidalRightAction D M := by
  letI := actionOfMonoidalFunctorToEndofunctorMop
    (Prod.sectR (𝟙_ C) Dᴹᵒᵖ ⋙ curriedActionMop (C × Dᴹᵒᵖ) M)
  exact MonoidalRightAction.rightActionOfMonoidalOppositeLeftAction D M

/-- The native restricted left action has the actual separated product functor. -/
theorem productFirstLeft_actionLeft_eq (c : C) :
    letI := productFirstLeftAction C Dᴹᵒᵖ M
    actionLeft M c = actionLeft (C := C × Dᴹᵒᵖ) M (c, 𝟙_ Dᴹᵒᵖ) := rfl

/-- The native restricted right action has the opposite separated product functor. -/
theorem productSecondRight_actionRight_eq (d : D) :
    letI := productSecondRightAction C D M
    MonoidalRightAction.actionRight M d =
      actionLeft (C := C × Dᴹᵒᵖ) M (𝟙_ C, MonoidalOpposite.mop d) := rfl

/-- The actual native left restriction associator as a whole endofunctor Iso. -/
@[expose] def productRestrictedCActionTensor (c c' : C) :
    actionLeft M (c ⊗ c', 𝟙_ Dᴹᵒᵖ) ≅
      actionLeft M (c', 𝟙_ Dᴹᵒᵖ) ⋙ actionLeft M (c, 𝟙_ Dᴹᵒᵖ) := by
  letI := productFirstLeftAction C Dᴹᵒᵖ M
  exact ((actionAssocNatIso C M).app c).app c'

/-- The actual native right restriction associator, with reversed opposite arguments. -/
@[expose] def productRestrictedDActionTensor (d d' : D) :
    actionLeft M (𝟙_ C, MonoidalOpposite.mop (d ⊗ d')) ≅
      actionLeft M (𝟙_ C, MonoidalOpposite.mop d) ⋙
        actionLeft M (𝟙_ C, MonoidalOpposite.mop d') := by
  letI := productSecondRightAction C D M
  exact ((MonoidalRightAction.actionAssocNatIso D M).app d).app d'

/-- Restriction preserves the full native C tensor comparison, including the unit correction. -/
theorem productRestrictedCActionTensor_eq (c c' : C) :
    productRestrictedCActionTensor C D M c c' =
      productCActionTensor (D := Dᴹᵒᵖ) M c c' := by
  apply Iso.ext
  apply NatTrans.ext
  funext m
  rfl

/-- Restriction preserves the full native D tensor comparison in the reversed tensor order. -/
theorem productRestrictedDActionTensor_eq (d d' : D) :
    productRestrictedDActionTensor C D M d d' =
      productDActionTensor (C := C) M (MonoidalOpposite.mop d')
        (MonoidalOpposite.mop d) := by
  apply Iso.ext
  apply NatTrans.ext
  funext m
  rfl

/-- The actual native left restriction unit retains the genuine product action unit. -/
@[expose] def productRestrictedCUnit : actionLeft M (𝟙_ C, 𝟙_ Dᴹᵒᵖ) ≅ 𝟭 M := by
  letI := productFirstLeftAction C Dᴹᵒᵖ M
  exact actionUnitNatIso C M

/-- The actual native right restriction unit retains the genuine product action unit. -/
@[expose] def productRestrictedDUnit : actionLeft M (𝟙_ C, 𝟙_ Dᴹᵒᵖ) ≅ 𝟭 M := by
  letI := productSecondRightAction C D M
  exact MonoidalRightAction.actionUnitNatIso D M

theorem productRestrictedCUnit_eq : productRestrictedCUnit C D M =
    actionUnitNatIso (C × Dᴹᵒᵖ) M := by
  apply Iso.ext
  apply NatTrans.ext
  funext m
  simp only [productRestrictedCUnit, actionUnitNatIso_hom_app]
  change ((curriedActionMop (C × Dᴹᵒᵖ) M).map
    (𝟙 ((𝟙_ C, 𝟙_ Dᴹᵒᵖ) : C × Dᴹᵒᵖ))).unmop.app m ≫
    (λₗ[(C × Dᴹᵒᵖ)] m).hom = (λₗ[(C × Dᴹᵒᵖ)] m).hom
  change (𝟙 ((𝟙_ C, 𝟙_ Dᴹᵒᵖ) : C × Dᴹᵒᵖ)) ⊵ₗ m ≫
    (λₗ[(C × Dᴹᵒᵖ)] m).hom = (λₗ[(C × Dᴹᵒᵖ)] m).hom
  simp only [id_actionHomLeft, Category.id_comp]

theorem productRestrictedDUnit_eq : productRestrictedDUnit C D M =
    actionUnitNatIso (C × Dᴹᵒᵖ) M := by
  apply Iso.ext
  apply NatTrans.ext
  funext m
  simp only [productRestrictedDUnit, MonoidalRightAction.actionUnitNatIso_hom_app,
    actionUnitNatIso_hom_app]
  change ((curriedActionMop (C × Dᴹᵒᵖ) M).map
    (𝟙 ((𝟙_ C, 𝟙_ Dᴹᵒᵖ) : C × Dᴹᵒᵖ))).unmop.app m ≫
    (λₗ[(C × Dᴹᵒᵖ)] m).hom = (λₗ[(C × Dᴹᵒᵖ)] m).hom
  change (𝟙 ((𝟙_ C, 𝟙_ Dᴹᵒᵖ) : C × Dᴹᵒᵖ)) ⊵ₗ m ≫
    (λₗ[(C × Dᴹᵒᵖ)] m).hom = (λₗ[(C × Dᴹᵒᵖ)] m).hom
  simp only [id_actionHomLeft, Category.id_comp]

/-- The first original mixed pentagon for the actual native restricted C associator. -/
theorem productRestricted_mixedPentagonC (c c' : C) (d : D) :
    productActionCommute M (c ⊗ c') (MonoidalOpposite.mop d) ≪≫
      Functor.isoWhiskerLeft (actionLeft M (𝟙_ C, MonoidalOpposite.mop d))
        (productRestrictedCActionTensor C D M c c') =
    Functor.isoWhiskerRight (productRestrictedCActionTensor C D M c c')
        (actionLeft M (𝟙_ C, MonoidalOpposite.mop d)) ≪≫
      Functor.associator (actionLeft M (c', 𝟙_ Dᴹᵒᵖ)) (actionLeft M (c, 𝟙_ Dᴹᵒᵖ))
        (actionLeft M (𝟙_ C, MonoidalOpposite.mop d)) ≪≫
      Functor.isoWhiskerLeft (actionLeft M (c', 𝟙_ Dᴹᵒᵖ))
        (productActionCommute M c (MonoidalOpposite.mop d)) ≪≫
      (Functor.associator (actionLeft M (c', 𝟙_ Dᴹᵒᵖ))
        (actionLeft M (𝟙_ C, MonoidalOpposite.mop d)) (actionLeft M (c, 𝟙_ Dᴹᵒᵖ))).symm ≪≫
      Functor.isoWhiskerRight (productActionCommute M c' (MonoidalOpposite.mop d))
        (actionLeft M (c, 𝟙_ Dᴹᵒᵖ)) ≪≫
      Functor.associator (actionLeft M (𝟙_ C, MonoidalOpposite.mop d))
        (actionLeft M (c', 𝟙_ Dᴹᵒᵖ)) (actionLeft M (c, 𝟙_ Dᴹᵒᵖ)) := by
  rw [productRestrictedCActionTensor_eq]
  exact productActionCommute_tensorC M c c' (MonoidalOpposite.mop d)

/-- The second original mixed pentagon uses the actual right action's W,Z order. -/
theorem productRestricted_mixedPentagonD (c : C) (d d' : D) :
    productActionCommute M c (MonoidalOpposite.mop (d ⊗ d')) ≪≫
      Functor.isoWhiskerRight (productRestrictedDActionTensor C D M d d')
        (actionLeft M (c, 𝟙_ Dᴹᵒᵖ)) =
    Functor.isoWhiskerLeft (actionLeft M (c, 𝟙_ Dᴹᵒᵖ))
        (productRestrictedDActionTensor C D M d d') ≪≫
      (Functor.associator (actionLeft M (c, 𝟙_ Dᴹᵒᵖ))
        (actionLeft M (𝟙_ C, MonoidalOpposite.mop d))
        (actionLeft M (𝟙_ C, MonoidalOpposite.mop d'))).symm ≪≫
      Functor.isoWhiskerRight (productActionCommute M c (MonoidalOpposite.mop d))
        (actionLeft M (𝟙_ C, MonoidalOpposite.mop d')) ≪≫
      Functor.associator (actionLeft M (𝟙_ C, MonoidalOpposite.mop d))
        (actionLeft M (c, 𝟙_ Dᴹᵒᵖ)) (actionLeft M (𝟙_ C, MonoidalOpposite.mop d')) ≪≫
      Functor.isoWhiskerLeft (actionLeft M (𝟙_ C, MonoidalOpposite.mop d))
        (productActionCommute M c (MonoidalOpposite.mop d')) ≪≫
      (Functor.associator (actionLeft M (𝟙_ C, MonoidalOpposite.mop d))
        (actionLeft M (𝟙_ C, MonoidalOpposite.mop d')) (actionLeft M (c, 𝟙_ Dᴹᵒᵖ))).symm := by
  rw [productRestrictedDActionTensor_eq]
  exact productActionCommute_tensorD M c (MonoidalOpposite.mop d') (MonoidalOpposite.mop d)

/-- The original right-unit triangle retains the genuine native restricted right action unit. -/
theorem productRestricted_unitRight (c : C) :
    productActionCommute M c (𝟙_ Dᴹᵒᵖ) ≪≫
      Functor.isoWhiskerRight (productRestrictedDUnit C D M)
        (actionLeft M (c, 𝟙_ Dᴹᵒᵖ)) ≪≫
      Functor.leftUnitor (actionLeft M (c, 𝟙_ Dᴹᵒᵖ)) =
    Functor.isoWhiskerLeft (actionLeft M (c, 𝟙_ Dᴹᵒᵖ))
        (productRestrictedDUnit C D M) ≪≫
      Functor.rightUnitor (actionLeft M (c, 𝟙_ Dᴹᵒᵖ)) := by
  rw [productRestrictedDUnit_eq]
  exact productActionCommute_unitRight M c

/-- The original left-unit triangle retains the genuine native restricted left action unit. -/
theorem productRestricted_unitLeft (d : D) :
    productActionCommute M (𝟙_ C) (MonoidalOpposite.mop d) ≪≫
      Functor.isoWhiskerLeft (actionLeft M (𝟙_ C, MonoidalOpposite.mop d))
        (productRestrictedCUnit C D M) ≪≫
      Functor.rightUnitor (actionLeft M (𝟙_ C, MonoidalOpposite.mop d)) =
    Functor.isoWhiskerRight (productRestrictedCUnit C D M)
        (actionLeft M (𝟙_ C, MonoidalOpposite.mop d)) ≪≫
      Functor.leftUnitor (actionLeft M (𝟙_ C, MonoidalOpposite.mop d)) := by
  rw [productRestrictedCUnit_eq]
  exact productActionCommute_unitLeft M (MonoidalOpposite.mop d)

end CategoryTheory.MonoidalCategory.MonoidalLeftAction
