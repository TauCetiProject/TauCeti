/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Diagram.Ribbon.TargetFunctoriality

/-! Scalars of actual closed ribbon terms under target transport. -/

public section

open CategoryTheory MonoidalCategory

universe u₁ v₁ u₂ v₂

namespace TauCeti.RibbonSignature.TargetFunctoriality

variable {S : RibbonSignature} {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RigidCategory C] [BraidedCategory C] [BalancedCategory C] [PivotalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  [RigidCategory D] [BraidedCategory D] [BalancedCategory D] [PivotalCategory D]

noncomputable section

omit [MonoidalCategory D] [RigidCategory D] [BraidedCategory D] [BalancedCategory D]
  [PivotalCategory D] in
/-- Scalar of an actual closed term, with the evaluator's chosen empty-boundary casts. -/
def closedScalar (I : S.couponSignature.Interpretation C) (f : S.Term [] []) :
    𝟙_ C ⟶ 𝟙_ C :=
  eqToHom I.ribbonEvaluation_obj_nil.symm ≫ I.ribbonEvaluation.map f ≫
    eqToHom I.ribbonEvaluation_obj_nil

private theorem comparisonUnit_hom (I : S.couponSignature.Interpretation C)
    (H : C ⥤ D) [H.Monoidal] :
    let e := formalComparison I H (S.wordObject []) ≪≫
      (eqToIso (ribbonEvaluation_obj_transportedInterpretation I H (S.wordObject []))).symm;
    e.hom ≫ eqToHom (transportedInterpretation I H).ribbonEvaluation_obj_nil =
      H.map (eqToHom I.ribbonEvaluation_obj_nil) ≫ Functor.OplaxMonoidal.η H := by
  dsimp only
  have hI : Functor.OplaxMonoidal.η I.ribbonEvaluation =
      eqToHom I.ribbonEvaluation_obj_nil := by
    have h : DualitySignature.FreeRigid.mapWordIso I.ribbonEvaluation RigidObject.unit ≪≫
        Iso.refl (𝟙_ C) = eqToIso I.ribbonEvaluation_obj_nil := by
      simpa only [RibbonSignature.wordObject_nil, RigidObject.evalIso_unit,
        RigidObject.eval_unit] using
        I.ribbonEvaluation_mapWordIso_trans_evalIso_evaluationColor (S.wordObject [])
    have hh := congrArg Iso.hom
      ((Iso.trans_refl (DualitySignature.FreeRigid.mapWordIso I.ribbonEvaluation
        RigidObject.unit)).symm.trans h)
    exact (DualitySignature.FreeRigid.mapWordIso_unit_hom I.ribbonEvaluation).symm.trans hh
  rw [Iso.trans_hom, Iso.symm_hom]
  have hf : (formalComparison I H (S.wordObject [])).hom =
      Functor.OplaxMonoidal.η (I.ribbonEvaluation ⋙ H) := by
    simpa only [RibbonSignature.wordObject_nil] using formalComparison_unit_hom I H
  have hunit : (formalComparison I H (S.wordObject [])).hom =
      H.map (eqToHom I.ribbonEvaluation_obj_nil) ≫ Functor.OplaxMonoidal.η H :=
    hf.trans ((Functor.OplaxMonoidal.comp_η I.ribbonEvaluation H).trans
      (congrArg (fun v => H.map v ≫ Functor.OplaxMonoidal.η H) hI))
  apply eq_of_heq
  exact (comp_eqToHom_heq
    ((formalComparison I H (S.wordObject [])).hom ≫
      (eqToIso (ribbonEvaluation_obj_transportedInterpretation I H (S.wordObject []))).inv)
    (transportedInterpretation I H).ribbonEvaluation_obj_nil).trans
      ((comp_eqToHom_heq (formalComparison I H (S.wordObject [])).hom
        (ribbonEvaluation_obj_transportedInterpretation I H (S.wordObject [])).symm).trans
          (heq_of_eq hunit))

/-- Every actual closed term transports through H's native unit comparisons. -/
theorem closedScalar_transport (I : S.couponSignature.Interpretation C)
    (H : C ⥤ D) [H.Braided]
    (hθ : ∀ X : C, H.map (BalancedCategory.twist.hom.app X) =
      BalancedCategory.twist.hom.app (H.obj X))
    (hφ : ∀ X : C, H.map (pivotalIsoApp X).hom ≫
      (H.mapDoubleRightDualIso X).hom = (pivotalIsoApp (H.obj X)).hom)
    (f : S.Term [] []) :
    closedScalar (transportedInterpretation I H) f =
      Functor.LaxMonoidal.ε H ≫ H.map (closedScalar I f) ≫
        Functor.OplaxMonoidal.η H := by
  let J := transportedInterpretation I H
  let e := formalComparison I H (S.wordObject []) ≪≫
    (eqToIso (ribbonEvaluation_obj_transportedInterpretation I H (S.wordObject []))).symm
  have hk : e.hom ≫ eqToHom J.ribbonEvaluation_obj_nil =
      H.map (eqToHom I.ribbonEvaluation_obj_nil) ≫ Functor.OplaxMonoidal.η H :=
    comparisonUnit_hom I H
  have hk' : e.hom = H.map (eqToHom I.ribbonEvaluation_obj_nil) ≫
      Functor.OplaxMonoidal.η H ≫ eqToHom J.ribbonEvaluation_obj_nil.symm := by
    have h := congrArg (· ≫ eqToHom J.ribbonEvaluation_obj_nil.symm) hk
    simpa only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] using h
  have pre : Functor.LaxMonoidal.ε H ≫
      H.map (eqToHom I.ribbonEvaluation_obj_nil.symm) ≫ e.hom =
        eqToHom J.ribbonEvaluation_obj_nil.symm := by
    rw [hk', ← H.map_comp_assoc]
    simp only [eqToHom_trans, eqToHom_refl, H.map_id, Category.id_comp,
      Functor.Monoidal.ε_η_assoc]
  have hn := targetComparison_naturality I H hθ hφ f
  have component := targetComparison_wordComponent I H hθ hφ ([] : List (RibbonPort S.Color))
  rw [← Iso.app_hom, component] at hn
  change H.map (I.ribbonEvaluation.map f) ≫ e.hom = e.hom ≫ J.ribbonEvaluation.map f at hn
  calc
    closedScalar J f = eqToHom J.ribbonEvaluation_obj_nil.symm ≫
        J.ribbonEvaluation.map f ≫ eqToHom J.ribbonEvaluation_obj_nil := rfl
    _ = Functor.LaxMonoidal.ε H ≫ H.map (eqToHom I.ribbonEvaluation_obj_nil.symm) ≫
        (e.hom ≫ J.ribbonEvaluation.map f) ≫ eqToHom J.ribbonEvaluation_obj_nil := by
      rw [← pre]
      simp only [Category.assoc]
    _ = Functor.LaxMonoidal.ε H ≫ H.map (eqToHom I.ribbonEvaluation_obj_nil.symm) ≫
        (H.map (I.ribbonEvaluation.map f) ≫ e.hom) ≫ eqToHom J.ribbonEvaluation_obj_nil :=
      congrArg (fun k => Functor.LaxMonoidal.ε H ≫
        H.map (eqToHom I.ribbonEvaluation_obj_nil.symm) ≫ k ≫
          eqToHom J.ribbonEvaluation_obj_nil) hn.symm
    _ = Functor.LaxMonoidal.ε H ≫ H.map (closedScalar I f) ≫
        Functor.OplaxMonoidal.η H := by
      simp only [Category.assoc]
      rw [hk]
      simp only [closedScalar, Functor.map_comp, Category.assoc]

end

end TauCeti.RibbonSignature.TargetFunctoriality
