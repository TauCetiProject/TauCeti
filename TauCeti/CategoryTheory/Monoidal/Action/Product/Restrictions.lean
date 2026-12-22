/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module
/- AI assistance: aided by Muse Spark, Codex, Claude -/
public import TauCeti.CategoryTheory.Monoidal.Action.Product.Commute.Coherence
public import Mathlib.CategoryTheory.Monoidal.Action.Opposites
/-! # Native restrictions of a product monoidal action

The first restriction uses `Prod.sectL` and the native left-action constructor
`actionOfMonoidalFunctorToEndofunctorMop`. The second uses `Prod.sectR` into the
monoidal opposite, followed by
`MonoidalRightAction.rightActionOfMonoidalOppositeLeftAction`. Both restrictions
reuse the native associator and unit comparisons.

The mixed pentagons and unit triangles below are inherited from the ordinary
product-action comparisons in `Product.Commute.Coherence`. The results concern
monoidal actions of ordinary product categories.

## References

The categorical coherence pattern of the middle associator and the two mixed
pentagons is described in P. Etingof, S. Gelaki, D. Nikshych and V. Ostrik,
*Tensor Categories*, AMS Mathematical Surveys and Monographs 205 (2015),
Definition 7.1.7, printed p.133. The two additional pentagons and two unit triangles
are also part of the bimodule-category definition in C. L. Douglas,
C. Schommer-Pries and N. Snyder, *The balanced tensor product of module categories*,
arXiv:1406.4204v3, printed p.8 (continuation of Definition 2.1).

These references supply the coherence pattern for `productRestricted_mixedPentagonC`,
`productRestricted_mixedPentagonD`, `productRestricted_unitRight` and
`productRestricted_unitLeft`. This file concerns ordinary product-category actions;
it makes no assertion about linearity, finiteness, exactness or a Deligne product.
-/
public section
namespace CategoryTheory.MonoidalCategory.MonoidalLeftAction
open CategoryTheory MonoidalCategory
open scoped MonoidalLeftAction MonoidalRightAction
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

section First
variable [MonoidalLeftAction (C × D) M]

/-- The native restricted left action has the actual separated product functor. -/
@[simp] theorem productFirstLeft_actionLeft_eq (c : C) :
    letI := productFirstLeftAction C D M
    actionLeft M c = actionLeft (C := C × D) M (c, 𝟙_ D) := by rfl

/-- Actor morphisms of the first restriction act through the first product section. -/
@[simp] theorem productFirstLeft_actionHomLeft_eq {c c' : C} (f : c ⟶ c') (m : M) :
    letI := productFirstLeftAction C D M
    f ⊵ₗ m = (Prod.mkHom f (𝟙 (𝟙_ D))) ⊵ₗ m := by rfl

/-- Joint actor and module morphisms are the product action through the first section.
The native constructor already has a simp projection, so this equation is not a simp rule. -/
theorem productFirstLeft_actionHom_eq {c c' : C} (f : c ⟶ c')
    {m m' : M} (τ : m ⟶ m') :
    letI := productFirstLeftAction C D M
    f ⊙ₗₘ τ = (Prod.mkHom f (𝟙 (𝟙_ D))) ⊙ₗₘ τ := by
  simp only [MonoidalLeftAction.actionHom_def]
  rfl

/-- The actual native left restriction associator as a whole endofunctor Iso. -/
def productRestrictedCActionTensor (c c' : C) :
    actionLeft M (c ⊗ c', 𝟙_ D) ≅
      actionLeft M (c', 𝟙_ D) ⋙ actionLeft M (c, 𝟙_ D) := by
  letI := productFirstLeftAction C D M
  exact ((actionAssocNatIso C M).app c).app c'

/-- Restriction preserves the full native C tensor comparison, including the unit correction. -/
@[simp] theorem productRestrictedCActionTensor_eq (c c' : C) :
    productRestrictedCActionTensor C D M c c' =
      productCActionTensor (D := D) M c c' := by
  apply Iso.ext
  apply NatTrans.ext
  funext m
  rw [productCActionTensor_hom_app]
  rfl

/-- The actual native left restriction unit retains the genuine product action unit. -/
def productRestrictedCUnit : actionLeft M (𝟙_ C, 𝟙_ D) ≅ 𝟭 M := by
  letI := productFirstLeftAction C D M
  exact actionUnitNatIso C M

/-- Shared native constructor calculation for the first restriction's unit component. -/
private theorem restrictedFirstUnit_hom_app (m : M) :
    (productRestrictedCUnit C D M).hom.app m = (λₗ[(C × D)] m).hom := by
  simp only [productRestrictedCUnit, actionUnitNatIso_hom_app]
  -- The composite monoidal functor's unit is its mapped section unit followed by η.
  change ((curriedActionMop (C × D) M).map
    (𝟙 ((𝟙_ C, 𝟙_ D) : C × D))).unmop.app m ≫
    (λₗ[(C × D)] m).hom = (λₗ[(C × D)] m).hom
  rw [curriedActionMop_map_unmop_app]
  rw [id_actionHomLeft]
  exact Category.id_comp _

@[simp] theorem productRestrictedCUnit_eq : productRestrictedCUnit C D M =
    actionUnitNatIso (C × D) M := by
  apply Iso.ext
  apply NatTrans.ext
  funext m
  exact restrictedFirstUnit_hom_app C D M m

/-- The native C associator is the restricted tensor comparison. -/
theorem productFirstLeft_actionAssocNatIso_eq (c c' : C) :
    letI := productFirstLeftAction C D M
    ((actionAssocNatIso C M).app c).app c' =
      productRestrictedCActionTensor C D M c c' := by rfl

/-- The native hom component projects to the restricted C tensor comparison.
Mathlib already simplifies the native constructor, so this projection is not a simp rule. -/
theorem productFirstLeft_actionAssocIso_hom (c c' : C) (m : M) :
    letI := productFirstLeftAction C D M
    (αₗ c c' m).hom =
      (productRestrictedCActionTensor C D M c c').hom.app m := by rfl

/-- The native inv component projects to the restricted C tensor comparison.
Mathlib already simplifies the native constructor, so this projection is not a simp rule. -/
theorem productFirstLeft_actionAssocIso_inv (c c' : C) (m : M) :
    letI := productFirstLeftAction C D M
    (αₗ c c' m).inv =
      (productRestrictedCActionTensor C D M c c').inv.app m := by rfl

/-- The native C unit is the restricted unit comparison. -/
theorem productFirstLeft_actionUnitNatIso_eq :
    letI := productFirstLeftAction C D M
    actionUnitNatIso C M = productRestrictedCUnit C D M := by rfl

/-- The native hom component projects to the restricted C unit comparison.
Mathlib already simplifies the native constructor, so this projection is not a simp rule. -/
theorem productFirstLeft_actionUnitIso_hom (m : M) :
    letI := productFirstLeftAction C D M
    (λₗ[C] m).hom =
      (productRestrictedCUnit C D M).hom.app m := by rfl

/-- The native inv component projects to the restricted C unit comparison.
Mathlib already simplifies the native constructor, so this projection is not a simp rule. -/
theorem productFirstLeft_actionUnitIso_inv (m : M) :
    letI := productFirstLeftAction C D M
    (λₗ[C] m).inv =
      (productRestrictedCUnit C D M).inv.app m := by rfl

end First

section Mixed
variable [MonoidalLeftAction (C × Dᴹᵒᵖ) M]

/-- Native right D restriction of the opposite second product actor. -/
@[expose, instance_reducible] def productSecondRightAction : MonoidalRightAction D M := by
  letI := actionOfMonoidalFunctorToEndofunctorMop
    (Prod.sectR (𝟙_ C) Dᴹᵒᵖ ⋙ curriedActionMop (C × Dᴹᵒᵖ) M)
  exact MonoidalRightAction.rightActionOfMonoidalOppositeLeftAction D M

/-- The native restricted right action has the opposite separated product functor. -/
@[simp] theorem productSecondRight_actionRight_eq (d : D) :
    letI := productSecondRightAction C D M
    MonoidalRightAction.actionRight M d =
      actionLeft (C := C × Dᴹᵒᵖ) M (𝟙_ C, MonoidalOpposite.mop d) := by rfl

/-- Actor morphisms of the right restriction act through the opposite second section. -/
@[simp] theorem productSecondRight_actionHomRight_eq {d d' : D} (g : d ⟶ d') (m : M) :
    letI := productSecondRightAction C D M
    m ⊴ᵣ g = (Prod.mkHom (𝟙 (𝟙_ C)) g.mop) ⊵ₗ m := by rfl

/-- Joint module and actor morphisms are the opposite second product action. -/
@[simp] theorem productSecondRight_actionHom_eq {m m' : M} (τ : m ⟶ m')
    {d d' : D} (g : d ⟶ d') :
    letI := productSecondRightAction C D M
    τ ⊙ᵣₘ g = (Prod.mkHom (𝟙 (𝟙_ C)) g.mop) ⊙ₗₘ τ := by
  -- The opposite-left constructor uses the actor-first left action composition.
  change (Prod.mkHom (𝟙 (𝟙_ C)) g.mop) ⊵ₗ m ≫
      (𝟙_ C, MonoidalOpposite.mop d') ⊴ₗ τ = _
  rw [MonoidalLeftAction.actionHom_def]

/-- The actual native right restriction associator, with reversed opposite arguments. -/
def productRestrictedDActionTensor (d d' : D) :
    actionLeft M (𝟙_ C, MonoidalOpposite.mop (d ⊗ d')) ≅
      actionLeft M (𝟙_ C, MonoidalOpposite.mop d) ⋙
        actionLeft M (𝟙_ C, MonoidalOpposite.mop d') := by
  letI := productSecondRightAction C D M
  exact ((MonoidalRightAction.actionAssocNatIso D M).app d).app d'

/-- Restriction preserves the full native D tensor comparison in the reversed tensor order. -/
@[simp] theorem productRestrictedDActionTensor_eq (d d' : D) :
    productRestrictedDActionTensor C D M d d' =
      productDActionTensor (C := C) M (MonoidalOpposite.mop d')
        (MonoidalOpposite.mop d) := by
  apply Iso.ext
  apply NatTrans.ext
  funext m
  rw [productDActionTensor_hom_app]
  rfl

/-- The actual native right restriction unit retains the genuine product action unit. -/
def productRestrictedDUnit : actionLeft M (𝟙_ C, 𝟙_ Dᴹᵒᵖ) ≅ 𝟭 M := by
  letI := productSecondRightAction C D M
  exact MonoidalRightAction.actionUnitNatIso D M

@[simp] theorem productRestrictedDUnit_eq : productRestrictedDUnit C D M =
    actionUnitNatIso (C × Dᴹᵒᵖ) M := by
  apply Iso.ext
  apply NatTrans.ext
  funext m
  -- Both native constructors have the same unit component; reuse the first restriction.
  have h := congrArg (fun e => e.hom.app m) (productRestrictedCUnit_eq C Dᴹᵒᵖ M)
  -- Opposite-left to right conversion preserves the unit component definitionally.
  change (productRestrictedCUnit C Dᴹᵒᵖ M).hom.app m =
    (actionUnitNatIso (C × Dᴹᵒᵖ) M).hom.app m
  exact h

/-- The native D associator is the restricted tensor comparison. -/
theorem productSecondRight_actionAssocNatIso_eq (d d' : D) :
    letI := productSecondRightAction C D M
    ((MonoidalRightAction.actionAssocNatIso D M).app d).app d' =
      productRestrictedDActionTensor C D M d d' := by rfl

/-- The native hom component projects to the restricted D tensor comparison. -/
@[simp] theorem productSecondRight_actionAssocIso_hom (d d' : D) (m : M) :
    letI := productSecondRightAction C D M
    (αᵣ m d d').hom =
      (productRestrictedDActionTensor C D M d d').hom.app m := by rfl

/-- The native inv component projects to the restricted D tensor comparison. -/
@[simp] theorem productSecondRight_actionAssocIso_inv (d d' : D) (m : M) :
    letI := productSecondRightAction C D M
    (αᵣ m d d').inv =
      (productRestrictedDActionTensor C D M d d').inv.app m := by rfl

/-- The native D unit is the restricted unit comparison. -/
theorem productSecondRight_actionUnitNatIso_eq :
    letI := productSecondRightAction C D M
    MonoidalRightAction.actionUnitNatIso D M = productRestrictedDUnit C D M := by rfl

/-- The native hom component projects to the restricted D unit comparison. -/
@[simp] theorem productSecondRight_actionUnitIso_hom (m : M) :
    letI := productSecondRightAction C D M
    (ρᵣ[D] m).hom =
      (productRestrictedDUnit C D M).hom.app m := by rfl

/-- The native inv component projects to the restricted D unit comparison. -/
@[simp] theorem productSecondRight_actionUnitIso_inv (m : M) :
    letI := productSecondRightAction C D M
    (ρᵣ[D] m).inv =
      (productRestrictedDUnit C D M).inv.app m := by rfl

/-- The first original mixed pentagon for the actual native restricted C associator. -/
theorem productRestricted_mixedPentagonC (c c' : C) (d : D) :
    productActionCommute M (c ⊗ c') (MonoidalOpposite.mop d) ≪≫
      Functor.isoWhiskerLeft (actionLeft M (𝟙_ C, MonoidalOpposite.mop d))
        (productRestrictedCActionTensor C Dᴹᵒᵖ M c c') =
    Functor.isoWhiskerRight (productRestrictedCActionTensor C Dᴹᵒᵖ M c c')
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
        (productRestrictedCUnit C Dᴹᵒᵖ M) ≪≫
      Functor.rightUnitor (actionLeft M (𝟙_ C, MonoidalOpposite.mop d)) =
    Functor.isoWhiskerRight (productRestrictedCUnit C Dᴹᵒᵖ M)
        (actionLeft M (𝟙_ C, MonoidalOpposite.mop d)) ≪≫
      Functor.leftUnitor (actionLeft M (𝟙_ C, MonoidalOpposite.mop d)) := by
  rw [productRestrictedCUnit_eq]
  exact productActionCommute_unitLeft M (MonoidalOpposite.mop d)

end Mixed

end CategoryTheory.MonoidalCategory.MonoidalLeftAction
