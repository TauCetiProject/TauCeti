/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Diagram.Ribbon.TargetFunctoriality

/-!
# Coherence of direct and iterated ribbon target transport

Composite functors preserve the specified twist and pivotal data. Direct and iterated
transport then agree through the native word comparison built from the actual colour maps.
-/

public section

open CategoryTheory MonoidalCategory

universe u₁ v₁ u₂ v₂ u₃ v₃

namespace TauCeti.RibbonSignature.TargetFunctoriality


variable {S : RibbonSignature}
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [RigidCategory C]
  [BraidedCategory C] [BalancedCategory C] [PivotalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [RigidCategory D]
  [BraidedCategory D] [BalancedCategory D] [PivotalCategory D]
  {E : Type u₃} [Category.{v₃} E] [MonoidalCategory E] [RigidCategory E]
  [BraidedCategory E] [BalancedCategory E] [PivotalCategory E]

noncomputable section

omit [RigidCategory C] [PivotalCategory C] [RigidCategory D] [PivotalCategory D]
  [RigidCategory E] [PivotalCategory E] in
/-- The chosen twist is preserved by the actual composite, without a new premise. -/
theorem compositeTwist (H : C ⥤ D) (K : D ⥤ E)
    (hH : ∀ X : C, H.map (BalancedCategory.twist.hom.app X) =
      BalancedCategory.twist.hom.app (H.obj X))
    (hK : ∀ X : D, K.map (BalancedCategory.twist.hom.app X) =
      BalancedCategory.twist.hom.app (K.obj X)) (X : C) :
    (H ⋙ K).map (BalancedCategory.twist.hom.app X) =
      BalancedCategory.twist.hom.app ((H ⋙ K).obj X) := by
  simp only [Functor.comp_map, Functor.comp_obj]
  rw [hH X, hK (H.obj X)]

omit [BraidedCategory C] [BalancedCategory C] [BraidedCategory D] [BalancedCategory D]
  [BraidedCategory E] [BalancedCategory E] in
/-- The actual bidual-comparison composition law supplies composite pivotal preservation. -/
theorem compositePivotal (H : C ⥤ D) (K : D ⥤ E) [H.Monoidal] [K.Monoidal]
    (hH : ∀ X : C, H.map (pivotalIsoApp X).hom ≫
      (H.mapDoubleRightDualIso X).hom = (pivotalIsoApp (H.obj X)).hom)
    (hK : ∀ X : D, K.map (pivotalIsoApp X).hom ≫
      (K.mapDoubleRightDualIso X).hom = (pivotalIsoApp (K.obj X)).hom) (X : C) :
    (H ⋙ K).map (pivotalIsoApp X).hom ≫ ((H ⋙ K).mapDoubleRightDualIso X).hom =
      (pivotalIsoApp ((H ⋙ K).obj X)).hom := by
  rw [Functor.mapDoubleRightDualIso_comp]
  change K.map (H.map (pivotalIsoApp X).hom) ≫
    (K.map (H.mapDoubleRightDualIso X).hom ≫
      (K.mapDoubleRightDualIso (H.obj X)).hom) = _
  rw [← Category.assoc, ← K.map_comp, hH X]
  simpa only [Functor.comp_obj] using hK (H.obj X)

omit [BraidedCategory E] [BalancedCategory E] [PivotalCategory E] in
/-- Iterated and direct transport have the same chosen color images. -/
theorem compositeColorObject (I : S.couponSignature.Interpretation C)
    (H : C ⥤ D) (K : D ⥤ E) [H.Monoidal] [K.Monoidal] (c : S.Color) :
    (transportedInterpretation (transportedInterpretation I H) K).obj c =
      (transportedInterpretation I (H ⋙ K)).obj c := by
  simp only [transportedInterpretation_obj, Functor.comp_obj]

/-- The colour component of the direct inverse followed by actual iterated transport.
The chosen color equality is the previously verified one. -/
theorem compositionColorCoherence (I : S.couponSignature.Interpretation C)
    (H : C ⥤ D) (K : D ⥤ E) [H.Braided] [K.Braided]
    (hθH : ∀ X : C, H.map (BalancedCategory.twist.hom.app X) =
      BalancedCategory.twist.hom.app (H.obj X))
    (hφH : ∀ X : C, H.map (pivotalIsoApp X).hom ≫
      (H.mapDoubleRightDualIso X).hom = (pivotalIsoApp (H.obj X)).hom)
    (hθK : ∀ X : D, K.map (BalancedCategory.twist.hom.app X) =
      BalancedCategory.twist.hom.app (K.obj X))
    (hφK : ∀ X : D, K.map (pivotalIsoApp X).hom ≫
      (K.mapDoubleRightDualIso X).hom = (pivotalIsoApp (K.obj X)).hom)
    (c : S.Color) :
    let J := transportedInterpretation I H;
    let L := transportedInterpretation I (H ⋙ K);
    let M := transportedInterpretation J K;
    ((targetComparison I (H ⋙ K) (compositeTwist H K hθH hθK)
        (compositePivotal H K hφH hφK)).app
          (DualitySignature.FreeRigid.of (S := S.toDualitySignature) c)).symm ≪≫
      K.mapIso ((targetComparison I H hθH hφH).app
        (DualitySignature.FreeRigid.of (S := S.toDualitySignature) c)) ≪≫
      (targetComparison J K hθK hφK).app
        (DualitySignature.FreeRigid.of (S := S.toDualitySignature) c) =
      L.evaluationColor c ≪≫ (eqToIso (compositeColorObject I H K c)).symm ≪≫
        (M.evaluationColor c).symm := by
  dsimp only
  let J := transportedInterpretation I H
  have hJK : colorComparison J K c = K.mapIso (J.evaluationColor c) := by
    apply Iso.ext
    rw [colorComparison_hom, Functor.mapIso_hom]
  have hsrc : colorComparison I (H ⋙ K) c = K.mapIso (colorComparison I H c) := by
    apply Iso.ext
    rw [colorComparison_hom, Functor.mapIso_hom, colorComparison_hom, Functor.comp_map]
  have hcast : eqToHom (transportedInterpretation_obj I (H ⋙ K) c) ≫
      K.map (eqToHom (transportedInterpretation_obj I H c).symm) ≫
        eqToHom (transportedInterpretation_obj J K c).symm =
      eqToHom (compositeColorObject I H K c).symm := by
    rw [eqToHom_map, eqToHom_trans_assoc, eqToHom_trans]
  apply Iso.ext
  rw [targetComparison_colorComponent, targetComparison_colorComponent,
    targetComparison_colorComponent, hsrc, hJK]
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    Functor.mapIso_hom, Functor.mapIso_inv, Functor.map_comp, Category.assoc,
    J,
    eqToIso.hom, eqToIso.inv]
  rw [← K.map_comp_assoc, Iso.inv_hom_id, K.map_id, Category.id_comp]
  have hcancelJ : K.map (J.evaluationColor c).inv ≫ K.map (J.evaluationColor c).hom =
      𝟙 (K.obj (J.obj c)) := by
    rw [← K.map_comp, Iso.inv_hom_id, K.map_id]
  rw [reassoc_of% hcancelJ, reassoc_of% hcast]

/-- Direct and iterated comparison agree on every formal rigid object.
No composite compatibility premise is added. -/
theorem compositionWordCoherence (I : S.couponSignature.Interpretation C)
    (H : C ⥤ D) (K : D ⥤ E) [H.Braided] [K.Braided]
    (hθH : ∀ X : C, H.map (BalancedCategory.twist.hom.app X) =
      BalancedCategory.twist.hom.app (H.obj X))
    (hφH : ∀ X : C, H.map (pivotalIsoApp X).hom ≫
      (H.mapDoubleRightDualIso X).hom = (pivotalIsoApp (H.obj X)).hom)
    (hθK : ∀ X : D, K.map (BalancedCategory.twist.hom.app X) =
      BalancedCategory.twist.hom.app (K.obj X))
    (hφK : ∀ X : D, K.map (pivotalIsoApp X).hom ≫
      (K.mapDoubleRightDualIso X).hom = (pivotalIsoApp (K.obj X)).hom)
    (X : RigidObject S.Color) :
    let J := transportedInterpretation I H;
    let L := transportedInterpretation I (H ⋙ K);
    let M := transportedInterpretation J K;
    let e := fun c : S.Color => L.evaluationColor c ≪≫
      (eqToIso (compositeColorObject I H K c)).symm ≪≫ (M.evaluationColor c).symm;
    let δ := DualitySignature.FreeRigid.wordIso L.ribbonEvaluation M.ribbonEvaluation e X;
    (targetComparison I (H ⋙ K) (compositeTwist H K hθH hθK)
        (compositePivotal H K hφH hφK)).hom.app
          (⟨X⟩ : S.toDualitySignature.FreeRigid) ≫ δ.hom =
      K.map ((targetComparison I H hθH hφH).hom.app
        (⟨X⟩ : S.toDualitySignature.FreeRigid)) ≫
          (targetComparison J K hθK hφK).hom.app
            (⟨X⟩ : S.toDualitySignature.FreeRigid) := by
  dsimp only
  let J := transportedInterpretation I H
  let L := transportedInterpretation I (H ⋙ K)
  let M := transportedInterpretation J K
  let α := targetComparison I (H ⋙ K) (compositeTwist H K hθH hθK)
    (compositePivotal H K hφH hφK)
  let β := (Functor.associator I.ribbonEvaluation H K).symm ≪≫
    Functor.isoWhiskerRight (targetComparison I H hθH hφH) K ≪≫
      targetComparison J K hθK hφK
  let γ : L.ribbonEvaluation ≅ M.ribbonEvaluation := α.symm ≪≫ β
  have : NatTrans.IsMonoidal γ.hom := by
    dsimp only [γ, α, β, J]
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom]
    infer_instance
  have he : (fun c : S.Color =>
      γ.app (DualitySignature.FreeRigid.of (S := S.toDualitySignature) c)) =
      (fun c : S.Color => L.evaluationColor c ≪≫
        (eqToIso (compositeColorObject I H K c)).symm ≪≫ (M.evaluationColor c).symm) := by
    funext c
    apply Iso.ext
    have hc := congrArg Iso.hom (compositionColorCoherence I H K hθH hφH hθK hφK c)
    simpa only [γ, α, β, J, L, M, Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv,
      NatTrans.comp_app, Functor.associator_inv_app, Functor.isoWhiskerRight_hom,
      Functor.whiskerRight_app, Functor.mapIso_hom, Functor.comp_obj,
      Category.id_comp, Category.assoc] using hc
  have hw := congrArg Iso.hom
    (DualitySignature.FreeRigid.wordIso_app (S := S.toDualitySignature) γ X)
  rw [he, Iso.app_hom] at hw
  rw [hw]
  change α.hom.app _ ≫ γ.hom.app _ = _
  simp only [γ, β, J, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Functor.associator_inv_app, Functor.isoWhiskerRight_hom, Functor.whiskerRight_app,
    Functor.comp_obj, Iso.hom_inv_id_app_assoc, Category.id_comp]

end

end TauCeti.RibbonSignature.TargetFunctoriality
