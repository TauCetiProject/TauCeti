/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module
/- AI assistance: aided by Muse Spark, Codex, Claude -/
public import TauCeti.CategoryTheory.Monoidal.Action.Product.Commute.Basic
public import TauCeti.CategoryTheory.Monoidal.Braided.Prod
public import Mathlib.CategoryTheory.Monoidal.Action.End
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
/-! # Tensor coherence of commuting product actions -/
public section
namespace CategoryTheory.MonoidalCategory.MonoidalLeftAction
open CategoryTheory MonoidalCategory
open scoped MonoidalLeftAction
universe v₁ v₂ v₃ u₁ u₂ u₃
variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  (M : Type u₃) [Category.{v₃} M] [MonoidalLeftAction (C × D) M]

attribute [local instance] endofunctorMonoidalCategory

/-- The native tensor comparison for the separated C-action endofunctors. -/
@[expose] def productCActionTensor (c c' : C) :
    actionLeft M (c ⊗ c', 𝟙_ D) ≅
      actionLeft M (c', 𝟙_ D) ⋙ actionLeft M (c, 𝟙_ D) :=
  (Functor.Monoidal.μIso
    (Prod.sectL C (𝟙_ D) ⋙ curriedActionMop (C × D) M) c c').symm.unmop

/-- The native tensor comparison for the separated D-action endofunctors. -/
@[expose] def productDActionTensor (d d' : D) :
    actionLeft M (𝟙_ C, d ⊗ d') ≅
      actionLeft M (𝟙_ C, d') ⋙ actionLeft M (𝟙_ C, d) :=
  (Functor.Monoidal.μIso
    (Prod.sectR (𝟙_ C) D ⋙ curriedActionMop (C × D) M) d d').symm.unmop
/-- The full separated C-actor hexagon, including the D-unit tensor constraint. -/
theorem productActorExchange_tensorC (c c' : C) (d : D) :
    productActorExchange (c ⊗ c') d =
    tensorIso (Iso.refl ((𝟙_ C, d) : C × D))
      (Functor.Monoidal.μIso (Prod.sectL C (𝟙_ D)) c c').symm ≪≫
      (α_ ((𝟙_ C, d) : C × D) (c, 𝟙_ D) (c', 𝟙_ D)).symm ≪≫
      tensorIso (productActorExchange c d) (Iso.refl ((c', 𝟙_ D) : C × D)) ≪≫
      α_ ((c, 𝟙_ D) : C × D) (𝟙_ C, d) (c', 𝟙_ D) ≪≫
      tensorIso (Iso.refl ((c, 𝟙_ D) : C × D)) (productActorExchange c' d) ≪≫
      (α_ ((c, 𝟙_ D) : C × D) (c', 𝟙_ D) (𝟙_ C, d)).symm ≪≫
      tensorIso (Functor.Monoidal.μIso (Prod.sectL C (𝟙_ D)) c c')
        (Iso.refl ((𝟙_ C, d) : C × D)) := by
  apply Iso.ext
  apply Prod.hom_ext <;>
    dsimp [productActorExchange, productActorExchangeNatIso,
      Functor.Monoidal.μIso, tensorIso, Iso.prod,
      leftUnitorNatIso, rightUnitorNatIso] <;>
    simp only [Prod.sectL_μ, Prod.sectL_δ] <;> monoidal

/-- The full separated D-actor hexagon, including the C-unit tensor constraint. -/
theorem productActorExchange_tensorD (c : C) (d d' : D) :
    productActorExchange c (d ⊗ d') =
    tensorIso (Functor.Monoidal.μIso (Prod.sectR (𝟙_ C) D) d d').symm
      (Iso.refl ((c, 𝟙_ D) : C × D)) ≪≫
      α_ ((𝟙_ C, d) : C × D) (𝟙_ C, d') (c, 𝟙_ D) ≪≫
      tensorIso (Iso.refl ((𝟙_ C, d) : C × D)) (productActorExchange c d') ≪≫
      (α_ ((𝟙_ C, d) : C × D) (c, 𝟙_ D) (𝟙_ C, d')).symm ≪≫
      tensorIso (productActorExchange c d) (Iso.refl ((𝟙_ C, d') : C × D)) ≪≫
      α_ ((c, 𝟙_ D) : C × D) (𝟙_ C, d) (𝟙_ C, d') ≪≫
      tensorIso (Iso.refl ((c, 𝟙_ D) : C × D))
        (Functor.Monoidal.μIso (Prod.sectR (𝟙_ C) D) d d') := by
  apply Iso.ext
  apply Prod.hom_ext <;>
    dsimp [productActorExchange, productActorExchangeNatIso,
      Functor.Monoidal.μIso, tensorIso, Iso.prod,
      leftUnitorNatIso, rightUnitorNatIso] <;>
    monoidal
private def mappedActorExchange {E : Type*} [Category E] [MonoidalCategory E]
    (F : C × D ⥤ E) [F.Monoidal] (c : C) (d : D) :
    F.obj (𝟙_ C, d) ⊗ F.obj (c, 𝟙_ D) ≅ F.obj (c, 𝟙_ D) ⊗ F.obj (𝟙_ C, d) :=
  Functor.Monoidal.μIso F (𝟙_ C, d) (c, 𝟙_ D) ≪≫
    F.mapIso (productActorExchange c d) ≪≫
    (Functor.Monoidal.μIso F (c, 𝟙_ D) (𝟙_ C, d)).symm

private theorem productActorExchange_mapped_tensorC
    {E : Type*} [Category E] [MonoidalCategory E]
    (F : C × D ⥤ E) [F.Monoidal] (c c' : C) (d : D) :
    mappedActorExchange F (c ⊗ c') d ≪≫
      tensorIso (Functor.Monoidal.μIso (Prod.sectL C (𝟙_ D) ⋙ F) c c').symm
        (Iso.refl (F.obj (𝟙_ C, d))) =
    tensorIso (Iso.refl (F.obj (𝟙_ C, d)))
      (Functor.Monoidal.μIso (Prod.sectL C (𝟙_ D) ⋙ F) c c').symm ≪≫
      (α_ (F.obj (𝟙_ C, d)) (F.obj (c, 𝟙_ D)) (F.obj (c', 𝟙_ D))).symm ≪≫
      tensorIso (mappedActorExchange F c d) (Iso.refl (F.obj (c', 𝟙_ D))) ≪≫
      α_ (F.obj (c, 𝟙_ D)) (F.obj (𝟙_ C, d)) (F.obj (c', 𝟙_ D)) ≪≫
      tensorIso (Iso.refl (F.obj (c, 𝟙_ D))) (mappedActorExchange F c' d) ≪≫
      (α_ (F.obj (c, 𝟙_ D)) (F.obj (c', 𝟙_ D)) (F.obj (𝟙_ C, d))).symm := by
  have h := congrArg (fun I =>
    Functor.Monoidal.μIso F (𝟙_ C, d) (c ⊗ c', 𝟙_ D) ≪≫ F.mapIso I ≪≫
      (Functor.Monoidal.μIso F (c ⊗ c', 𝟙_ D) (𝟙_ C, d)).symm ≪≫
      tensorIso (Functor.Monoidal.μIso (Prod.sectL C (𝟙_ D) ⋙ F) c c').symm
        (Iso.refl (F.obj (𝟙_ C, d))))
    (productActorExchange_tensorC c c' d)
  apply Iso.ext
  have hHom := congrArg Iso.hom h
  have hCancel := inv_hom_whiskerRight_assoc
    (F.mapIso (Functor.Monoidal.μIso (Prod.sectL C (𝟙_ D)) c c').symm) (F.obj (𝟙_ C, d))
    (Functor.OplaxMonoidal.δ F (c, 𝟙_ D) (c', 𝟙_ D) ▷ F.obj (𝟙_ C, d))
  simp only [Functor.mapIso_hom, Functor.mapIso_inv, Iso.symm_hom, Iso.symm_inv,
    Functor.Monoidal.μIso_hom, Functor.Monoidal.μIso_inv] at hCancel
  simpa only [mappedActorExchange, Functor.OplaxMonoidal.comp_δ,
    Functor.LaxMonoidal.comp_μ, Prod.sectL_obj, Prod.sectR_obj,
    Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom, Functor.mapIso_inv, Functor.Monoidal.μIso_hom,
    Functor.Monoidal.μIso_inv, tensorIso_hom, Iso.refl_hom, Functor.map_comp,
    Functor.map_id, Functor.Monoidal.map_tensor, Functor.Monoidal.map_associator,
    Functor.Monoidal.map_associator_inv, Functor.Monoidal.map_whiskerLeft,
    Functor.Monoidal.map_whiskerRight, Category.assoc,
    Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.δ_μ_assoc,
    Functor.Monoidal.μ_δ, Functor.Monoidal.δ_μ,
    Functor.Monoidal.whiskerLeft_μ_δ, Functor.Monoidal.whiskerLeft_δ_μ,
    Functor.Monoidal.whiskerRight_μ_δ, Functor.Monoidal.whiskerRight_δ_μ,
    Functor.Monoidal.whiskerLeft_μ_δ_assoc, Functor.Monoidal.whiskerLeft_δ_μ_assoc,
    Functor.Monoidal.whiskerRight_μ_δ_assoc, Functor.Monoidal.whiskerRight_δ_μ_assoc,
    tensorHom_def, comp_whiskerRight, whiskerLeft_comp, id_whiskerRight,
    whiskerLeft_id, hCancel,
    Category.id_comp, Category.comp_id] using hHom
private theorem productActorExchange_mapped_tensorD
    {E : Type*} [Category E] [MonoidalCategory E]
    (F : C × D ⥤ E) [F.Monoidal] (c : C) (d d' : D) :
    mappedActorExchange F c (d ⊗ d') ≪≫
      tensorIso (Iso.refl (F.obj (c, 𝟙_ D)))
        (Functor.Monoidal.μIso (Prod.sectR (𝟙_ C) D ⋙ F) d d').symm =
    tensorIso (Functor.Monoidal.μIso (Prod.sectR (𝟙_ C) D ⋙ F) d d').symm
      (Iso.refl (F.obj (c, 𝟙_ D))) ≪≫
      α_ (F.obj (𝟙_ C, d)) (F.obj (𝟙_ C, d')) (F.obj (c, 𝟙_ D)) ≪≫
      tensorIso (Iso.refl (F.obj (𝟙_ C, d))) (mappedActorExchange F c d') ≪≫
      (α_ (F.obj (𝟙_ C, d)) (F.obj (c, 𝟙_ D)) (F.obj (𝟙_ C, d'))).symm ≪≫
      tensorIso (mappedActorExchange F c d) (Iso.refl (F.obj (𝟙_ C, d'))) ≪≫
      α_ (F.obj (c, 𝟙_ D)) (F.obj (𝟙_ C, d)) (F.obj (𝟙_ C, d')) := by
  have h := congrArg (fun I =>
    Functor.Monoidal.μIso F (𝟙_ C, d ⊗ d') (c, 𝟙_ D) ≪≫ F.mapIso I ≪≫
      (Functor.Monoidal.μIso F (c, 𝟙_ D) (𝟙_ C, d ⊗ d')).symm ≪≫
      tensorIso (Iso.refl (F.obj (c, 𝟙_ D)))
        (Functor.Monoidal.μIso (Prod.sectR (𝟙_ C) D ⋙ F) d d').symm)
    (productActorExchange_tensorD c d d')
  apply Iso.ext
  have hHom := congrArg Iso.hom h
  have hCancel := whiskerLeft_inv_hom_assoc
    (F.obj (c, 𝟙_ D)) (F.mapIso (Functor.Monoidal.μIso (Prod.sectR (𝟙_ C) D) d d').symm)
    (F.obj (c, 𝟙_ D) ◁ Functor.OplaxMonoidal.δ F (𝟙_ C, d) (𝟙_ C, d'))
  simp only [Functor.mapIso_hom, Functor.mapIso_inv, Iso.symm_hom, Iso.symm_inv,
    Functor.Monoidal.μIso_hom, Functor.Monoidal.μIso_inv] at hCancel
  simpa only [mappedActorExchange, Functor.OplaxMonoidal.comp_δ,
    Functor.LaxMonoidal.comp_μ, Prod.sectL_obj, Prod.sectR_obj,
    Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom, Functor.mapIso_inv, Functor.Monoidal.μIso_hom,
    Functor.Monoidal.μIso_inv, tensorIso_hom, Iso.refl_hom, Functor.map_comp,
    Functor.map_id, Functor.Monoidal.map_tensor, Functor.Monoidal.map_associator,
    Functor.Monoidal.map_associator_inv, Functor.Monoidal.map_whiskerLeft,
    Functor.Monoidal.map_whiskerRight, Category.assoc,
    Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.δ_μ_assoc,
    Functor.Monoidal.μ_δ, Functor.Monoidal.δ_μ,
    Functor.Monoidal.whiskerLeft_μ_δ, Functor.Monoidal.whiskerLeft_δ_μ,
    Functor.Monoidal.whiskerRight_μ_δ, Functor.Monoidal.whiskerRight_δ_μ,
    Functor.Monoidal.whiskerLeft_μ_δ_assoc, Functor.Monoidal.whiskerLeft_δ_μ_assoc,
    Functor.Monoidal.whiskerRight_μ_δ_assoc, Functor.Monoidal.whiskerRight_δ_μ_assoc,
    tensorHom_def, comp_whiskerRight, whiskerLeft_comp, id_whiskerRight,
    whiskerLeft_id, hCancel,
    Category.id_comp, Category.comp_id] using hHom
/-- The C tensor action comparison is jointly natural in both actors and arbitrary M maps. -/
theorem productCActionTensor_naturality {c c₁ c' c₁' : C} {m m₁ : M}
    (f : c ⟶ c₁) (f' : c' ⟶ c₁') (τ : m ⟶ m₁) :
    (Prod.mkHom (f ⊗ₘ f') (𝟙 (𝟙_ D)) ⊙ₗₘ τ) ≫
        (productCActionTensor M c₁ c₁').hom.app m₁ =
    (productCActionTensor M c c').hom.app m ≫
      (Prod.mkHom f (𝟙 (𝟙_ D)) ⊙ₗₘ (Prod.mkHom f' (𝟙 (𝟙_ D)) ⊙ₗₘ τ)) := by
  have hSection := (Functor.OplaxMonoidal.δ_natural
    (Prod.sectL C (𝟙_ D)) f f').symm
  let fC := Prod.mkHom f (𝟙 (𝟙_ D))
  let fC' := Prod.mkHom f' (𝟙 (𝟙_ D))
  change Prod.mkHom (f ⊗ₘ f') (𝟙 (𝟙_ D)) ≫
    Functor.OplaxMonoidal.δ (Prod.sectL C (𝟙_ D)) c₁ c₁' =
      Functor.OplaxMonoidal.δ (Prod.sectL C (𝟙_ D)) c c' ≫ (fC ⊗ₘ fC') at hSection
  have hA : (Prod.mkHom (f ⊗ₘ f') (𝟙 (𝟙_ D)) ⊙ₗₘ τ) ≫
      (Functor.Monoidal.μIso (Prod.sectL C (𝟙_ D)) c₁ c₁').inv ⊵ₗ m₁ =
      (Functor.Monoidal.μIso (Prod.sectL C (𝟙_ D)) c c').inv ⊵ₗ m ≫ ((fC ⊗ₘ fC') ⊙ₗₘ τ) := by
    simp only [← actionHom_id, ← actionHom_comp, Category.comp_id, Category.id_comp,
      Functor.Monoidal.μIso_inv, hSection, fC, fC']
  have hB := actionAssocIso_hom_naturality fC fC' τ
  exact ((CommSq.mk hA).vert_comp (CommSq.mk hB)).w

/-- The D tensor action comparison is jointly natural in both actors and arbitrary M maps. -/
theorem productDActionTensor_naturality {d d₁ d' d₁' : D} {m m₁ : M}
    (g : d ⟶ d₁) (g' : d' ⟶ d₁') (τ : m ⟶ m₁) :
    (Prod.mkHom (𝟙 (𝟙_ C)) (g ⊗ₘ g') ⊙ₗₘ τ) ≫
        (productDActionTensor M d₁ d₁').hom.app m₁ =
    (productDActionTensor M d d').hom.app m ≫
      (Prod.mkHom (𝟙 (𝟙_ C)) g ⊙ₗₘ (Prod.mkHom (𝟙 (𝟙_ C)) g' ⊙ₗₘ τ)) := by
  have hSection := (Functor.OplaxMonoidal.δ_natural
    (Prod.sectR (𝟙_ C) D) g g').symm
  let gD := Prod.mkHom (𝟙 (𝟙_ C)) g
  let gD' := Prod.mkHom (𝟙 (𝟙_ C)) g'
  change Prod.mkHom (𝟙 (𝟙_ C)) (g ⊗ₘ g') ≫
    Functor.OplaxMonoidal.δ (Prod.sectR (𝟙_ C) D) d₁ d₁' =
      Functor.OplaxMonoidal.δ (Prod.sectR (𝟙_ C) D) d d' ≫ (gD ⊗ₘ gD') at hSection
  have hA : (Prod.mkHom (𝟙 (𝟙_ C)) (g ⊗ₘ g') ⊙ₗₘ τ) ≫
      (Functor.Monoidal.μIso (Prod.sectR (𝟙_ C) D) d₁ d₁').inv ⊵ₗ m₁ =
      (Functor.Monoidal.μIso (Prod.sectR (𝟙_ C) D) d d').inv ⊵ₗ m ≫ ((gD ⊗ₘ gD') ⊙ₗₘ τ) := by
    simp only [← actionHom_id, ← actionHom_comp, Category.comp_id, Category.id_comp,
      Functor.Monoidal.μIso_inv, hSection, gD, gD']
  have hB := actionAssocIso_hom_naturality gD gD' τ
  exact ((CommSq.mk hA).vert_comp (CommSq.mk hB)).w

private theorem mappedActorExchange_action (c : C) (d : D) :
    mappedActorExchange (curriedActionMop (C × D) M) c d =
      (productActionCommute M c d).mop := by
  apply Iso.ext
  apply Quiver.Hom.unmop_inj
  apply NatTrans.ext
  funext m
  change _ = (productActionCommute M c d).hom.app m
  rw [productActionCommute_hom_app]
  rfl

private theorem sectionCActionTensor_mop (c c' : C) :
    (Functor.Monoidal.μIso (Prod.sectL C (𝟙_ D) ⋙ curriedActionMop (C × D) M) c c').symm =
      (productCActionTensor (D := D) M c c').mop := rfl

private theorem sectionDActionTensor_mop (d d' : D) :
    (Functor.Monoidal.μIso (Prod.sectR (𝟙_ C) D ⋙ curriedActionMop (C × D) M) d d').symm =
      (productDActionTensor (C := C) M d d').mop := rfl

private theorem action_mop_tensor_id_left {F G : M ⥤ M} (I : F ≅ G) (K : M ⥤ M) :
    tensorIso I.mop (Iso.refl (MonoidalOpposite.mop K)) = (Functor.isoWhiskerLeft K I).mop := by
  apply Iso.ext
  change (𝟙 K ◫ I.hom).mop = (Functor.whiskerLeft K I.hom).mop
  exact congrArg Quiver.Hom.mop (Functor.id_hcomp K I.hom)

private theorem action_mop_tensor_id_right {F G : M ⥤ M} (I : F ≅ G) (K : M ⥤ M) :
    tensorIso (Iso.refl (MonoidalOpposite.mop K)) I.mop = (Functor.isoWhiskerRight I K).mop := by
  apply Iso.ext
  change (I.hom ◫ 𝟙 K).mop = (Functor.whiskerRight I.hom K).mop
  exact congrArg Quiver.Hom.mop (Functor.hcomp_id I.hom K)

private theorem action_end_associator (F G K : M ⥤ M) :
    α_ F G K = Functor.associator F G K := rfl

/-- The complete C-tensor commuting action hexagon, with every functor associator retained. -/
theorem productActionCommute_tensorC (c c' : C) (d : D) :
    productActionCommute M (c ⊗ c') d ≪≫
      Functor.isoWhiskerLeft (actionLeft M (𝟙_ C, d)) (productCActionTensor M c c') =
    Functor.isoWhiskerRight (productCActionTensor M c c') (actionLeft M (𝟙_ C, d)) ≪≫
      Functor.associator (actionLeft M (c', 𝟙_ D)) (actionLeft M (c, 𝟙_ D))
        (actionLeft M (𝟙_ C, d)) ≪≫
      Functor.isoWhiskerLeft (actionLeft M (c', 𝟙_ D)) (productActionCommute M c d) ≪≫
      (Functor.associator (actionLeft M (c', 𝟙_ D)) (actionLeft M (𝟙_ C, d))
        (actionLeft M (c, 𝟙_ D))).symm ≪≫
      Functor.isoWhiskerRight (productActionCommute M c' d) (actionLeft M (c, 𝟙_ D)) ≪≫
      Functor.associator (actionLeft M (𝟙_ C, d)) (actionLeft M (c', 𝟙_ D))
        (actionLeft M (c, 𝟙_ D)) := by
  have h := productActorExchange_mapped_tensorC (curriedActionMop (C × D) M) c c' d
  simp only [mappedActorExchange_action, sectionCActionTensor_mop] at h
  simp only [curriedActionMop, Functor.comp_obj, mopFunctor,
    action_mop_tensor_id_left, action_mop_tensor_id_right] at h
  apply Iso.ext
  have H := congrArg (fun I => (I.hom.unmop :
    actionLeft M (c ⊗ c', 𝟙_ D) ⋙ actionLeft M (𝟙_ C, d) ⟶
      actionLeft M (𝟙_ C, d) ⋙ (actionLeft M (c', 𝟙_ D) ⋙ actionLeft M (c, 𝟙_ D)))) h
  simpa only [mopFunctor, actionLeft, endofunctorMonoidalCategory, Iso.trans_hom,
    Iso.symm_hom, tensorIso_hom, Iso.refl_hom,
    unmop_comp, unmop_tensorHom, unmop_hom_associator, unmop_inv_associator,
    Functor.mapIso_hom, Quiver.Hom.unmop_mop, unmop_id,
    Functor.id_hcomp, Functor.hcomp_id, action_end_associator] using H

/-- The complete D-tensor commuting action hexagon, in the opposite tensor order. -/
theorem productActionCommute_tensorD (c : C) (d d' : D) :
    productActionCommute M c (d ⊗ d') ≪≫
      Functor.isoWhiskerRight (productDActionTensor M d d') (actionLeft M (c, 𝟙_ D)) =
    Functor.isoWhiskerLeft (actionLeft M (c, 𝟙_ D)) (productDActionTensor M d d') ≪≫
      (Functor.associator (actionLeft M (c, 𝟙_ D)) (actionLeft M (𝟙_ C, d'))
        (actionLeft M (𝟙_ C, d))).symm ≪≫
      Functor.isoWhiskerRight (productActionCommute M c d') (actionLeft M (𝟙_ C, d)) ≪≫
      Functor.associator (actionLeft M (𝟙_ C, d')) (actionLeft M (c, 𝟙_ D))
        (actionLeft M (𝟙_ C, d)) ≪≫
      Functor.isoWhiskerLeft (actionLeft M (𝟙_ C, d')) (productActionCommute M c d) ≪≫
      (Functor.associator (actionLeft M (𝟙_ C, d')) (actionLeft M (𝟙_ C, d))
        (actionLeft M (c, 𝟙_ D))).symm := by
  have h := productActorExchange_mapped_tensorD (curriedActionMop (C × D) M) c d d'
  simp only [mappedActorExchange_action, sectionDActionTensor_mop] at h
  simp only [curriedActionMop, Functor.comp_obj, mopFunctor,
    action_mop_tensor_id_left, action_mop_tensor_id_right] at h
  apply Iso.ext
  have H := congrArg (fun I => (I.hom.unmop :
    actionLeft M (c, 𝟙_ D) ⋙ actionLeft M (𝟙_ C, d ⊗ d') ⟶
      (actionLeft M (𝟙_ C, d') ⋙ actionLeft M (𝟙_ C, d)) ⋙ actionLeft M (c, 𝟙_ D))) h
  simpa only [mopFunctor, actionLeft, endofunctorMonoidalCategory, Iso.trans_hom,
    Iso.symm_hom, tensorIso_hom, Iso.refl_hom,
    unmop_comp, unmop_tensorHom, unmop_hom_associator, unmop_inv_associator,
    Functor.mapIso_hom, Quiver.Hom.unmop_mop, unmop_id,
    Functor.id_hcomp, Functor.hcomp_id, action_end_associator] using H

end CategoryTheory.MonoidalCategory.MonoidalLeftAction
