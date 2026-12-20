/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module
/- AI assistance: aided by Muse Spark and Codex -/
public import TauCeti.CategoryTheory.Monoidal.Action.Product.Commute.Coherence
public import TauCeti.CategoryTheory.Monoidal.Opposite
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
/-! # Native restrictions of a product monoidal action

The two mixed pentagons follow the direction of EGNO, *Tensor Categories*,
AMS 205 (2015), Definition 7.1.7, printed page 133. The second actor uses the
monoidal opposite convention of Definition 2.1.5, printed page 22.
DSPS, arXiv:1406.4204v3, Definition 2.1 (pages 7–8), specifies the additional
mixed pentagons and unit triangles. This file constructs ordinary product
restrictions and their coherence, with no Deligne product or linearity assertion.
-/
public section
namespace CategoryTheory.MonoidalCategory.MonoidalLeftAction
open CategoryTheory MonoidalCategory
open scoped MonoidalLeftAction
universe v₁ v₂ v₃ u₁ u₂ u₃
variable (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C]
  (D : Type u₂) [Category.{v₂} D] [MonoidalCategory D]

/-- The separated first actor, including the genuine second-coordinate unit. -/
@[expose] def productFirstActor : C ⥤ C × D where
  obj c := (c, 𝟙_ D)
  map f := Prod.mkHom f (𝟙 (𝟙_ D))

instance productFirstActorMonoidal : (productFirstActor C D).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    (F := productFirstActor C D) {
      εIso := Iso.refl _
      μIso c c' := (productCActorTensor (D := D) c c').symm
      μIso_hom_natural_left f c := by
        apply Prod.hom_ext <;> simp [productFirstActor, productCActorTensor]
      μIso_hom_natural_right c f := by
        apply Prod.hom_ext <;> simp [productFirstActor, productCActorTensor]
      associativity c c' c'' := by
        apply Prod.hom_ext <;>
          dsimp [productFirstActor, productCActorTensor, Iso.prod] <;> monoidal
      left_unitality c := by
        apply Prod.hom_ext <;>
          dsimp [productFirstActor, productCActorTensor, Iso.prod] <;> monoidal
      right_unitality c := by
        apply Prod.hom_ext <;>
          dsimp [productFirstActor, productCActorTensor, Iso.prod] <;> monoidal }

/-- The separated second actor, retaining the genuine first-coordinate unit. -/
@[expose] def productSecondActor : D ⥤ C × D where
  obj d := (𝟙_ C, d)
  map g := Prod.mkHom (𝟙 (𝟙_ C)) g

instance productSecondActorMonoidal : (productSecondActor C D).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    (F := productSecondActor C D) {
      εIso := Iso.refl _
      μIso d d' := (productDActorTensor (C := C) d d').symm
      μIso_hom_natural_left g d := by
        apply Prod.hom_ext <;> simp [productSecondActor, productDActorTensor]
      μIso_hom_natural_right d g := by
        apply Prod.hom_ext <;> simp [productSecondActor, productDActorTensor]
      associativity d d' d'' := by
        apply Prod.hom_ext <;>
          dsimp [productSecondActor, productDActorTensor, Iso.prod] <;> monoidal
      left_unitality d := by
        apply Prod.hom_ext <;>
          dsimp [productSecondActor, productDActorTensor, Iso.prod] <;> monoidal
      right_unitality d := by
        apply Prod.hom_ext <;>
          dsimp [productSecondActor, productDActorTensor, Iso.prod] <;> monoidal }

/-- Undo both tensor reversals through the native strong monoidal double-opposite
 equivalences. The tensor comparison retains the reversed arguments of `F`. -/
@[expose] def monoidalUnmopBoth (F : Cᴹᵒᵖ ⥤ Dᴹᵒᵖ) : C ⥤ D :=
  (MonoidalOpposite.mopMopEquivalence C).inverse ⋙
    F.opMop ⋙ (MonoidalOpposite.mopMopEquivalence D).functor

instance monoidalUnmopBothMonoidal (F : Cᴹᵒᵖ ⥤ Dᴹᵒᵖ) [F.Monoidal] :
    (monoidalUnmopBoth C D F).Monoidal := by
  dsimp only [monoidalUnmopBoth]
  infer_instance

private theorem nativeDoubleOpposite_inverse_δ_unmop (d d' : D) :
    (Functor.OplaxMonoidal.δ (MonoidalOpposite.mopMopEquivalence D).inverse d d').unmop =
      𝟙 (MonoidalOpposite.mop (d ⊗ d')) := by
  apply Quiver.Hom.unmop_inj
  exact MonoidalOpposite.mopMopEquivalenceInverseMonoidal_δ_unmop_unmop D d d'

private theorem nativeDoubleOpposite_inverse_η_unmop :
    (Functor.OplaxMonoidal.η (MonoidalOpposite.mopMopEquivalence D).inverse).unmop =
      𝟙 (𝟙_ Dᴹᵒᵖ) := by
  apply Quiver.Hom.unmop_inj
  exact MonoidalOpposite.mopMopEquivalenceInverseMonoidal_η_unmop_unmop D

private theorem nativeDoubleOpposite_inverse_obj_unmop
    {E : Type*} [Category E] (e : E) :
    ((MonoidalOpposite.mopMopEquivalence E).inverse.obj e).unmop =
      MonoidalOpposite.mop e := rfl

private theorem monoidalUnmopBoth_δ (F : Cᴹᵒᵖ ⥤ Dᴹᵒᵖ) [F.Monoidal] (c c' : C) :
    Functor.OplaxMonoidal.δ (monoidalUnmopBoth C D F) c c' =
      (Functor.OplaxMonoidal.δ F (MonoidalOpposite.mop c') (MonoidalOpposite.mop c)).unmop := by
  simp only [monoidalUnmopBoth, Functor.OplaxMonoidal.comp_δ, Functor.comp_map, Functor.opMop_obj,
    Functor.opMop_map, Functor.opMop_δ, MonoidalOpposite.mopMopEquivalence_functor_map,
    MonoidalOpposite.mopMopEquivalenceFunctorMonoidal_δ]
  simp only [nativeDoubleOpposite_inverse_obj_unmop,
    nativeDoubleOpposite_inverse_δ_unmop, Quiver.Hom.unmop_mop]
  change (F.map (𝟙 (MonoidalOpposite.mop (c ⊗ c')))).unmop ≫
    (Functor.OplaxMonoidal.δ F (MonoidalOpposite.mop c') (MonoidalOpposite.mop c)).unmop ≫
      𝟙 _ = _
  rw [F.map_id]
  simp only [unmop_id, Category.id_comp, Category.comp_id]

private theorem monoidalUnmopBoth_η (F : Cᴹᵒᵖ ⥤ Dᴹᵒᵖ) [F.Monoidal] :
    Functor.OplaxMonoidal.η (monoidalUnmopBoth C D F) =
      (Functor.OplaxMonoidal.η F).unmop := by
  simp only [monoidalUnmopBoth, Functor.OplaxMonoidal.comp_η, Functor.comp_map, Functor.opMop_obj,
    Functor.opMop_map, Functor.opMop_η, MonoidalOpposite.mopMopEquivalence_functor_map,
    MonoidalOpposite.mopMopEquivalenceFunctorMonoidal_η]
  simp only [nativeDoubleOpposite_inverse_η_unmop, Quiver.Hom.unmop_mop]
  change (F.map (𝟙 (𝟙_ Cᴹᵒᵖ))).unmop ≫ (Functor.OplaxMonoidal.η F).unmop ≫ 𝟙 _ = _
  rw [F.map_id]
  simp only [unmop_id, Category.id_comp, Category.comp_id]

variable (M : Type u₃) [Category.{v₃} M]
/-- Native left restriction through the first separated strong monoidal actor. -/
@[expose, instance_reducible] def productFirstLeftAction [MonoidalLeftAction (C × D) M] :
    MonoidalLeftAction C M :=
  actionOfMonoidalFunctorToEndofunctorMop
    (productFirstActor C D ⋙ curriedActionMop (C × D) M)

attribute [local instance] endofunctorMonoidalCategory

variable [MonoidalLeftAction (C × Dᴹᵒᵖ) M]
/-- Native right D restriction of the opposite second product actor. -/
@[expose, instance_reducible] def productSecondRightAction : MonoidalRightAction D M :=
  MonoidalRightAction.actionOfMonoidalFunctorToEndofunctor
    (monoidalUnmopBoth D (M ⥤ M)
      (productSecondActor C Dᴹᵒᵖ ⋙ curriedActionMop (C × Dᴹᵒᵖ) M))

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
  change (Functor.OplaxMonoidal.δ
    (monoidalUnmopBoth D (M ⥤ M)
      (productSecondActor C Dᴹᵒᵖ ⋙ curriedActionMop (C × Dᴹᵒᵖ) M)) d d').app m = _
  rw [monoidalUnmopBoth_δ]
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
  change (Functor.OplaxMonoidal.η
    (monoidalUnmopBoth D (M ⥤ M)
      (productSecondActor C Dᴹᵒᵖ ⋙ curriedActionMop (C × Dᴹᵒᵖ) M))).app m = _
  rw [monoidalUnmopBoth_η]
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
