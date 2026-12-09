/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Diagram.Ribbon.Evaluation
public import TauCeti.CategoryTheory.Monoidal.Free.DualitySignature.Interpretation
public import TauCeti.CategoryTheory.Monoidal.Rigid.Functor
public import TauCeti.CategoryTheory.Monoidal.Braided.Functor

/-!
# Transporting ribbon interpretations along a strong braided functor

User coupons are transported through complete ordered-word comparisons. The resulting
interpretation uses the chosen structures of D. If H preserves the chosen braiding, twist
and pivotal maps, the canonical word comparisons form a monoidal natural isomorphism
between the two evaluations on every formal free-rigid term.
-/

public section

open CategoryTheory MonoidalCategory

universe u₁ v₁ u₂ v₂

namespace TauCeti.RibbonSignature.TargetFunctoriality

variable {S : RibbonSignature} {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RigidCategory C] [BraidedCategory C] [BalancedCategory C] [PivotalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  [RigidCategory D] [BraidedCategory D] [BalancedCategory D] [PivotalCategory D]

noncomputable section

/-- Actual color image comparison, retaining EvalI's source-object equality. -/
def colorComparison (I : S.couponSignature.Interpretation C) (H : C ⥤ D)
    (c : S.Color) :
    (I.ribbonEvaluation ⋙ H).obj (DualitySignature.FreeRigid.of c) ≅ H.obj (I.obj c) :=
  H.mapIso (I.evaluationColor c)

omit [MonoidalCategory D] [RigidCategory D] [BraidedCategory D] [BalancedCategory D]
  [PivotalCategory D] in
/-- The chosen colour comparison maps the evaluator's single colour isomorphism. -/
theorem colorComparison_hom (I : S.couponSignature.Interpretation C) (H : C ⥤ D)
    (c : S.Color) : (colorComparison I H c).hom = H.map (I.evaluationColor c).hom := by
  rw [colorComparison, Functor.mapIso_hom]

/-- Native strong-monoidal word comparison followed by the color comparison extension.
Unit, tensor, left-dual and right-dual comparisons remain the native mapWordIso ones. -/
def formalComparison (I : S.couponSignature.Interpretation C) (H : C ⥤ D) [H.Monoidal]
    (X : RigidObject S.Color) :
    (I.ribbonEvaluation ⋙ H).obj (⟨X⟩ : S.toDualitySignature.FreeRigid) ≅
      RigidObject.eval (fun c : S.toDualitySignature.Obj => H.obj (I.obj c)) X :=
  DualitySignature.FreeRigid.mapWordIso (I.ribbonEvaluation ⋙ H) X ≪≫
    RigidObject.evalIso (colorComparison I H) X

omit [BraidedCategory D] [BalancedCategory D] [PivotalCategory D] in
/-- The full formal comparison is the native word comparison followed by the colour extension. -/
theorem formalComparison_hom (I : S.couponSignature.Interpretation C)
    (H : C ⥤ D) [H.Monoidal] (X : RigidObject S.Color) :
    (formalComparison I H X).hom =
      (DualitySignature.FreeRigid.mapWordIso (I.ribbonEvaluation ⋙ H) X).hom ≫
        (RigidObject.evalIso (colorComparison I H) X).hom := by
  rw [formalComparison, Iso.trans_hom]

omit [BraidedCategory D] [BalancedCategory D] [PivotalCategory D] in
/-- The native word comparison at a generating colour is the chosen colour comparison. -/
theorem formalComparison_of (I : S.couponSignature.Interpretation C)
    (H : C ⥤ D) [H.Monoidal] (c : S.Color) :
    formalComparison I H (RigidObject.of c) = colorComparison I H c := by
  dsimp only [formalComparison]
  rw [DualitySignature.FreeRigid.mapWordIso_of (S := S.toDualitySignature)
    (F := I.ribbonEvaluation ⋙ H) c, RigidObject.evalIso_of]
  exact Iso.refl_trans (colorComparison I H c)

/-- The complete ordered word comparison at the actual C interpretation of that word. -/
def interpretedWordComparison (I : S.couponSignature.Interpretation C)
    (H : C ⥤ D) [H.Monoidal] (a : List (RibbonPort S.Color)) :
    H.obj (RigidObject.eval (fun c : S.toDualitySignature.Obj => I.obj c) (S.wordObject a)) ≅
      RigidObject.eval (fun c : S.toDualitySignature.Obj => H.obj (I.obj c))
        (S.wordObject a) :=
  (H.mapIso (eqToIso (I.ribbonEvaluation_obj_mk (S.wordObject a)))).symm ≪≫
    formalComparison I H (S.wordObject a)

omit [BraidedCategory D] [BalancedCategory D] [PivotalCategory D] in
/-- The interpreted word comparison retains the actual source equality cast. -/
theorem interpretedWordComparison_hom (I : S.couponSignature.Interpretation C)
    (H : C ⥤ D) [H.Monoidal] (a : List (RibbonPort S.Color)) :
    (interpretedWordComparison I H a).hom =
      (H.mapIso (eqToIso (I.ribbonEvaluation_obj_mk (S.wordObject a)))).inv ≫
        (formalComparison I H (S.wordObject a)).hom := by
  rw [interpretedWordComparison, Iso.trans_hom, Iso.symm_hom]

/-- J transports user coupons through H and the actual complete-word comparisons.
Its ribbonEvaluation will use D's chosen braiding, twist and pivotal structure. -/
def transportedInterpretation (I : S.couponSignature.Interpretation C)
    (H : C ⥤ D) [H.Monoidal] : S.couponSignature.Interpretation D where
  obj c := H.obj (I.obj c)
  coupon g := (interpretedWordComparison I H (S.source g)).inv ≫
    H.map (I.coupon g) ≫ (interpretedWordComparison I H (S.target g)).hom

omit [BraidedCategory D] [BalancedCategory D] [PivotalCategory D] in
/-- The transported interpretation uses exactly H's image of each chosen color. -/
@[simp]
theorem transportedInterpretation_obj (I : S.couponSignature.Interpretation C)
    (H : C ⥤ D) [H.Monoidal] (c : S.Color) :
    (transportedInterpretation I H).obj c = H.obj (I.obj c) := by
  rw [transportedInterpretation]

omit [BraidedCategory D] [BalancedCategory D] [PivotalCategory D] in
/-- Coupons are conjugated by the actual complete ordered-word comparisons. -/
@[simp]
theorem transportedInterpretation_coupon (I : S.couponSignature.Interpretation C)
    (H : C ⥤ D) [H.Monoidal] (g : S.Coupon) :
    (transportedInterpretation I H).coupon g =
      eqToHom (congrArg (fun f : S.toDualitySignature.Obj → D =>
        RigidObject.eval f (S.wordObject (S.source g)))
          (funext (fun c => transportedInterpretation_obj I H c))) ≫
        ((interpretedWordComparison I H (S.source g)).inv ≫ H.map (I.coupon g) ≫
          (interpretedWordComparison I H (S.target g)).hom) ≫
            eqToHom (congrArg (fun f : S.toDualitySignature.Obj → D =>
              RigidObject.eval f (S.wordObject (S.target g)))
                (funext (fun c => transportedInterpretation_obj I H c))).symm := by
  let m := (interpretedWordComparison I H (S.source g)).inv ≫ H.map (I.coupon g) ≫
    (interpretedWordComparison I H (S.target g)).hom
  apply eq_of_heq
  have h : (transportedInterpretation I H).coupon g ≍ m := by
    simpa only [transportedInterpretation, m] using (HEq.rfl : m ≍ m)
  exact h.trans ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).symm

/-- EvalJ's actual formal image is compared with the chosen H-images of I's colors. -/
theorem ribbonEvaluation_obj_transportedInterpretation (I : S.couponSignature.Interpretation C)
    (H : C ⥤ D) [H.Monoidal] (X : RigidObject S.Color) :
    (transportedInterpretation I H).ribbonEvaluation.obj
        (⟨X⟩ : S.toDualitySignature.FreeRigid) =
      RigidObject.eval (fun c : S.toDualitySignature.Obj => H.obj (I.obj c)) X := by
  exact ((transportedInterpretation I H).ribbonEvaluation_obj_mk X).trans
    (congrArg (fun f : S.toDualitySignature.Obj → D => RigidObject.eval f X)
      (funext (fun c => transportedInterpretation_obj I H c)))

/-- The actual color comparison into EvalJ, including EvalJ's image equality. -/
private def transportedColorComparison (I : S.couponSignature.Interpretation C)
    (H : C ⥤ D) [H.Monoidal] (c : S.Color) :
    (I.ribbonEvaluation ⋙ H).obj (DualitySignature.FreeRigid.of c) ≅
      (transportedInterpretation I H).ribbonEvaluation.obj (DualitySignature.FreeRigid.of c) :=
  colorComparison I H c ≪≫
    ((transportedInterpretation I H).evaluationColor c).symm

/-- The native word comparison used in the single natural-isomorphism construction. -/
def comparisonWord (I : S.couponSignature.Interpretation C) (H : C ⥤ D) [H.Monoidal]
    (X : RigidObject S.Color) :
    (I.ribbonEvaluation ⋙ H).obj (⟨X⟩ : S.toDualitySignature.FreeRigid) ≅
      (transportedInterpretation I H).ribbonEvaluation.obj
        (⟨X⟩ : S.toDualitySignature.FreeRigid) :=
  DualitySignature.FreeRigid.wordIso (I.ribbonEvaluation ⋙ H)
    (transportedInterpretation I H).ribbonEvaluation (transportedColorComparison I H) X

omit [BraidedCategory D] [BalancedCategory D] [PivotalCategory D] in
/-- The canonical comparison at the empty formal boundary retains K's unit comparison. -/
theorem formalComparison_unit_hom (I : S.couponSignature.Interpretation C)
    (H : C ⥤ D) [H.Monoidal] :
    (formalComparison I H (.unit : RigidObject S.Color)).hom =
      CategoryTheory.Functor.OplaxMonoidal.η (I.ribbonEvaluation ⋙ H) := by
  dsimp only [formalComparison]
  have he := congrArg Iso.hom
    (RigidObject.evalIso_unit (colorComparison I H))
  simp only [Iso.refl_hom] at he
  exact (Iso.trans_hom _ _).trans
    ((congrArg₂ (· ≫ ·)
      (DualitySignature.FreeRigid.mapWordIso_unit_hom (I.ribbonEvaluation ⋙ H)) he).trans
        (Category.comp_id _))

omit [BraidedCategory D] [BalancedCategory D] [PivotalCategory D] in
/-- The canonical comparison at a tensor retains the native inverse tensorator. -/
theorem formalComparison_tensor_hom (I : S.couponSignature.Interpretation C)
    (H : C ⥤ D) [H.Monoidal] (X Y : RigidObject S.Color) :
    (formalComparison I H (X.tensor Y)).hom =
      CategoryTheory.Functor.OplaxMonoidal.δ (I.ribbonEvaluation ⋙ H)
        (⟨X⟩ : S.toDualitySignature.FreeRigid) (⟨Y⟩ : S.toDualitySignature.FreeRigid) ≫
          ((formalComparison I H X).hom ⊗ₘ (formalComparison I H Y).hom) := by
  dsimp only [formalComparison]
  have he := (congrArg Iso.hom
    (RigidObject.evalIso_tensor (colorComparison I H) X Y)).trans (tensorIso_hom _ _)
  refine (Iso.trans_hom _ _).trans
    ((congrArg₂ (· ≫ ·)
      (DualitySignature.FreeRigid.mapWordIso_tensor_hom (I.ribbonEvaluation ⋙ H) X Y)
      he).trans ?_)
  have ht := tensorHom_comp_tensorHom
    (DualitySignature.FreeRigid.mapWordIso (I.ribbonEvaluation ⋙ H) X).hom
    (DualitySignature.FreeRigid.mapWordIso (I.ribbonEvaluation ⋙ H) Y).hom
    (RigidObject.evalIso (colorComparison I H) X).hom
    (RigidObject.evalIso (colorComparison I H) Y).hom
  have hh := congrArg₂ (· ⊗ₘ ·)
    (Iso.trans_hom
      (DualitySignature.FreeRigid.mapWordIso (I.ribbonEvaluation ⋙ H) X)
      (RigidObject.evalIso (colorComparison I H) X)).symm
    (Iso.trans_hom
      (DualitySignature.FreeRigid.mapWordIso (I.ribbonEvaluation ⋙ H) Y)
      (RigidObject.evalIso (colorComparison I H) Y)).symm
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (ht.trans hh))

private theorem comparisonColorExtension (I : S.couponSignature.Interpretation C)
    (H : C ⥤ D) [H.Monoidal] (X : RigidObject S.Color) :
    RigidObject.evalIso (transportedColorComparison I H) X =
      RigidObject.evalIso (colorComparison I H) X ≪≫
        (RigidObject.evalIso (transportedInterpretation I H).evaluationColor X).symm := by
  let J := transportedInterpretation I H
  have he : transportedColorComparison I H = fun c =>
      colorComparison I H c ≪≫ (J.evaluationColor c).symm := by
    funext c
    rw [transportedColorComparison]
  exact (congrArg (fun e => RigidObject.evalIso e X) he).trans
    ((RigidObject.evalIso_trans _ _ X).trans
      (congrArg (RigidObject.evalIso (colorComparison I H) X ≪≫ ·)
        (RigidObject.evalIso_symm J.evaluationColor X)))

/-- The native wordIso is exactly the complete canonical comparison with EvalJ's image cast. -/
theorem comparisonWord_eq_formal (I : S.couponSignature.Interpretation C)
    (H : C ⥤ D) [H.Monoidal] (X : RigidObject S.Color) :
    comparisonWord I H X = formalComparison I H X ≪≫
      (eqToIso (ribbonEvaluation_obj_transportedInterpretation I H X)).symm := by
  let J := transportedInterpretation I H
  let K := I.ribbonEvaluation ⋙ H
  have hext : RigidObject.evalIso (transportedColorComparison I H) X =
      RigidObject.evalIso (colorComparison I H) X ≪≫
        (RigidObject.evalIso J.evaluationColor X).symm := comparisonColorExtension I H X
  have hinv : (RigidObject.evalIso J.evaluationColor X).symm ≪≫
      (DualitySignature.FreeRigid.mapWordIso J.ribbonEvaluation X).symm =
        (eqToIso (J.ribbonEvaluation_obj_mk X)).symm := by
    apply Iso.ext
    simpa only [Iso.trans_hom, Iso.symm_hom] using
      (Iso.trans_inv _ _).symm.trans
        (congrArg Iso.inv (J.ribbonEvaluation_mapWordIso_trans_evalIso_evaluationColor X))
  have hcast : (eqToIso (J.ribbonEvaluation_obj_mk X)).symm =
      (eqToIso (ribbonEvaluation_obj_transportedInterpretation I H X)).symm := by
    simp only [J, transportedInterpretation]
  calc
    comparisonWord I H X =
        DualitySignature.FreeRigid.mapWordIso K X ≪≫
          RigidObject.evalIso (transportedColorComparison I H) X ≪≫
            (DualitySignature.FreeRigid.mapWordIso J.ribbonEvaluation X).symm :=
      by
        dsimp only [comparisonWord]
        exact DualitySignature.FreeRigid.wordIso_eq_mapWordIso
          (S := S.toDualitySignature) K J.ribbonEvaluation (transportedColorComparison I H) X
    _ = DualitySignature.FreeRigid.mapWordIso K X ≪≫
        (RigidObject.evalIso (colorComparison I H) X ≪≫
          (RigidObject.evalIso J.evaluationColor X).symm) ≪≫
            (DualitySignature.FreeRigid.mapWordIso J.ribbonEvaluation X).symm :=
      congrArg (fun i => DualitySignature.FreeRigid.mapWordIso K X ≪≫ i ≪≫
        (DualitySignature.FreeRigid.mapWordIso J.ribbonEvaluation X).symm) hext
    _ = DualitySignature.FreeRigid.mapWordIso K X ≪≫
        RigidObject.evalIso (colorComparison I H) X ≪≫
          ((RigidObject.evalIso J.evaluationColor X).symm ≪≫
            (DualitySignature.FreeRigid.mapWordIso J.ribbonEvaluation X).symm) := by
      exact congrArg (DualitySignature.FreeRigid.mapWordIso K X ≪≫ ·)
        (Iso.trans_assoc (RigidObject.evalIso (colorComparison I H) X)
          (RigidObject.evalIso J.evaluationColor X).symm
          (DualitySignature.FreeRigid.mapWordIso J.ribbonEvaluation X).symm)
    _ = DualitySignature.FreeRigid.mapWordIso K X ≪≫
        RigidObject.evalIso (colorComparison I H) X ≪≫
          (eqToIso (J.ribbonEvaluation_obj_mk X)).symm :=
      congrArg (fun i => DualitySignature.FreeRigid.mapWordIso K X ≪≫
        RigidObject.evalIso (colorComparison I H) X ≪≫ i) hinv
    _ = formalComparison I H X ≪≫
        (eqToIso (ribbonEvaluation_obj_transportedInterpretation I H X)).symm := by
      dsimp only [formalComparison]
      exact (Iso.trans_assoc (DualitySignature.FreeRigid.mapWordIso K X)
        (RigidObject.evalIso (colorComparison I H) X)
        (eqToIso (J.ribbonEvaluation_obj_mk X)).symm).symm.trans
          (congrArg (formalComparison I H X ≪≫ ·) hcast)

/-- The actual forward tensorator is the inverse of the already proved canonical cast.
This uses the chosen evaluator instance and native strong-monoidal cancellation. -/
private theorem ribbonEvaluation_μ (I : S.couponSignature.Interpretation C)
    (X Y : S.toDualitySignature.FreeRigid) :
    CategoryTheory.Functor.LaxMonoidal.μ I.ribbonEvaluation X Y =
      eqToHom (I.ribbonEvaluation_obj_tensor X Y).symm := by
  apply (cancel_epi (CategoryTheory.Functor.OplaxMonoidal.δ I.ribbonEvaluation X Y)).1
  rw [CategoryTheory.Functor.Monoidal.δ_μ, DualitySignature.Interpretation.ribbonEvaluation_δ]
  simp only [eqToHom_trans, eqToHom_refl]

omit [RigidCategory D] [BalancedCategory D] [PivotalCategory D] in
/-- Shared structural square for both signed crossing cases.
No coupon-compatibility premise is needed: the native wordIso tensor equation
and the two target braiding naturality equations precede the full natural isomorphism. -/
private theorem wordIso_hom_comp_signed_braiding
    (F G : S.toDualitySignature.FreeRigid ⥤ D) [F.Monoidal] [G.Monoidal]
    (e : ∀ c : S.Color, F.obj (DualitySignature.FreeRigid.of c) ≅
      G.obj (DualitySignature.FreeRigid.of c)) (positive : Bool)
    (X Y : S.toDualitySignature.FreeRigid) :
    (CategoryTheory.Functor.OplaxMonoidal.δ F X Y ≫
      (if positive then (β_ (F.obj X) (F.obj Y)).hom
        else (β_ (F.obj Y) (F.obj X)).inv) ≫
          CategoryTheory.Functor.LaxMonoidal.μ F Y X) ≫
        (DualitySignature.FreeRigid.wordIso F G e (Y ⊗ X).as).hom =
      (DualitySignature.FreeRigid.wordIso F G e (X ⊗ Y).as).hom ≫
        (CategoryTheory.Functor.OplaxMonoidal.δ G X Y ≫
          (if positive then (β_ (G.obj X) (G.obj Y)).hom
            else (β_ (G.obj Y) (G.obj X)).inv) ≫
              CategoryTheory.Functor.LaxMonoidal.μ G Y X) := by
  have hXY := DualitySignature.FreeRigid.wordIso_tensor_hom F G e
    X Y
  have hYX := DualitySignature.FreeRigid.wordIso_tensor_hom F G e
    Y X
  have hB :
      (if positive then (β_ (F.obj X) (F.obj Y)).hom
        else (β_ (F.obj Y) (F.obj X)).inv) ≫
          ((DualitySignature.FreeRigid.wordIso F G e Y.as).hom ⊗ₘ
            (DualitySignature.FreeRigid.wordIso F G e X.as).hom) =
      ((DualitySignature.FreeRigid.wordIso F G e X.as).hom ⊗ₘ
        (DualitySignature.FreeRigid.wordIso F G e Y.as).hom) ≫
          (if positive then (β_ (G.obj X) (G.obj Y)).hom
            else (β_ (G.obj Y) (G.obj X)).inv) := by
    cases positive with
    | false =>
      exact (BraidedCategory.braiding_inv_naturality
        (DualitySignature.FreeRigid.wordIso F G e X.as).hom
        (DualitySignature.FreeRigid.wordIso F G e Y.as).hom).symm
    | true =>
      exact (BraidedCategory.braiding_naturality
        (DualitySignature.FreeRigid.wordIso F G e X.as).hom
        (DualitySignature.FreeRigid.wordIso F G e Y.as).hom).symm
  rw [hXY, hYX]
  simpa only [Category.assoc, CategoryTheory.Functor.Monoidal.μ_δ_assoc] using
    congrArg (fun k =>
      CategoryTheory.Functor.OplaxMonoidal.δ F X Y ≫ k ≫
        CategoryTheory.Functor.LaxMonoidal.μ G Y X) hB

/-- The public signed crossing image agrees with the actual chosen δ/μ data.
The complete two-port source and target remain the native tensor boundaries. -/
private theorem ribbonEvaluation_map_cross_eq_δ_braiding_μ (I : S.couponSignature.Interpretation C)
    (positive : Bool) (p q : RibbonPort S.Color) :
    I.ribbonEvaluation.map (S.cross positive p q) =
      CategoryTheory.Functor.OplaxMonoidal.δ I.ribbonEvaluation
        (⟨S.wordObject [p]⟩ : S.toDualitySignature.FreeRigid) ⟨S.wordObject [q]⟩ ≫
        (if positive then
          (β_ (I.ribbonEvaluation.obj (⟨S.wordObject [p]⟩ : S.toDualitySignature.FreeRigid))
            (I.ribbonEvaluation.obj (⟨S.wordObject [q]⟩ : S.toDualitySignature.FreeRigid))).hom
        else
          (β_ (I.ribbonEvaluation.obj (⟨S.wordObject [q]⟩ : S.toDualitySignature.FreeRigid))
            (I.ribbonEvaluation.obj (⟨S.wordObject [p]⟩ : S.toDualitySignature.FreeRigid))).inv) ≫
          CategoryTheory.Functor.LaxMonoidal.μ I.ribbonEvaluation
            (⟨S.wordObject [q]⟩ : S.toDualitySignature.FreeRigid) ⟨S.wordObject [p]⟩ := by
  let X : S.toDualitySignature.FreeRigid := ⟨S.wordObject [p]⟩
  let Y : S.toDualitySignature.FreeRigid := ⟨S.wordObject [q]⟩
  let eX := I.ribbonEvaluation_obj_singleton p
  let eY := I.ribbonEvaluation_obj_singleton q
  let eXY := I.ribbonEvaluation_obj_tensor X Y
  let eYX := I.ribbonEvaluation_obj_tensor Y X
  let eAB := congrArg₂ (fun A B : C => A ⊗ B) eX eY
  let eBA := congrArg₂ (fun A B : C => A ⊗ B) eY eX
  let b := if positive then
      (β_ (RigidObject.eval (fun c : S.toDualitySignature.Obj => I.obj c) p.object)
        (RigidObject.eval (fun c : S.toDualitySignature.Obj => I.obj c) q.object)).hom
    else
      (β_ (RigidObject.eval (fun c : S.toDualitySignature.Obj => I.obj c) q.object)
        (RigidObject.eval (fun c : S.toDualitySignature.Obj => I.obj c) p.object)).inv
  let a := if positive then (β_ (I.ribbonEvaluation.obj X) (I.ribbonEvaluation.obj Y)).hom
    else (β_ (I.ribbonEvaluation.obj Y) (I.ribbonEvaluation.obj X)).inv
  have hδ := DualitySignature.Interpretation.ribbonEvaluation_δ I X Y
  have hμ := ribbonEvaluation_μ I Y X
  have hB : a = eqToHom eAB ≫ b ≫ eqToHom eBA.symm :=
    CategoryTheory.signed_braiding_eq_eqToHom_comp eX eY positive
  have typed : CategoryTheory.Functor.OplaxMonoidal.δ I.ribbonEvaluation X Y ≫ a ≫
      CategoryTheory.Functor.LaxMonoidal.μ I.ribbonEvaluation Y X =
        eqToHom (eXY.trans eAB) ≫ b ≫ eqToHom (eYX.trans eBA).symm := by
    have step := congrArg₂ (· ≫ ·) hδ (congrArg₂ (· ≫ ·) hB hμ)
    simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans] using step
  have hActual : CategoryTheory.Functor.OplaxMonoidal.δ I.ribbonEvaluation X Y ≫ a ≫
      CategoryTheory.Functor.LaxMonoidal.μ I.ribbonEvaluation Y X ≍ b :=
    (conj_eqToHom_iff_heq _ _ (eXY.trans eAB) (eYX.trans eBA)).1 typed
  have hImage : I.ribbonEvaluation.map (S.cross positive p q) ≍ b :=
    (conj_eqToHom_iff_heq _ _
      ((I.ribbonEvaluation_obj_cons_cons p q []).trans eAB)
      ((I.ribbonEvaluation_obj_cons_cons q p []).trans eBA)).1
        (I.ribbonEvaluation_map_cross positive p q)
  exact eq_of_heq (hImage.trans hActual.symm)

/-- Both signed crossing cases use the native braided functor law and word square. -/
theorem map_cross_comp_comparisonWord_hom
    (I : S.couponSignature.Interpretation C) (H : C ⥤ D) [H.Braided]
    (positive : Bool) (p q : RibbonPort S.Color) :
    (I.ribbonEvaluation ⋙ H).map (S.cross positive p q) ≫
        (comparisonWord I H (S.wordObject [q, p])).hom =
      (comparisonWord I H (S.wordObject [p, q])).hom ≫
        (transportedInterpretation I H).ribbonEvaluation.map (S.cross positive p q) := by
  let J := transportedInterpretation I H
  let K := I.ribbonEvaluation ⋙ H
  let X : S.toDualitySignature.FreeRigid := ⟨S.wordObject [p]⟩
  let Y : S.toDualitySignature.FreeRigid := ⟨S.wordObject [q]⟩
  have image := (congrArg H.map (ribbonEvaluation_map_cross_eq_δ_braiding_μ I positive p q)).trans
    (CategoryTheory.Functor.map_δ_signed_braiding_μ_comp
      I.ribbonEvaluation H positive X Y)
  have targetImage := ribbonEvaluation_map_cross_eq_δ_braiding_μ J positive p q
  have tXY : (⟨S.wordObject [p, q]⟩ : S.toDualitySignature.FreeRigid) = X ⊗ Y :=
    S.mk_wordObject_cons_cons p q []
  have tYX : (⟨S.wordObject [q, p]⟩ : S.toDualitySignature.FreeRigid) = Y ⊗ X :=
    S.mk_wordObject_cons_cons q p []
  have wXY : S.wordObject [p, q] = (X ⊗ Y).as :=
    congrArg (fun T : S.toDualitySignature.FreeRigid => T.as) tXY
  have wYX : S.wordObject [q, p] = (Y ⊗ X).as :=
    congrArg (fun T : S.toDualitySignature.FreeRigid => T.as) tYX
  have comparisonXY : (comparisonWord I H (S.wordObject [p, q])).hom ≍
      (DualitySignature.FreeRigid.wordIso K J.ribbonEvaluation
        (transportedColorComparison I H) (X ⊗ Y).as).hom := by
    dsimp only [comparisonWord]
    rw [wXY]
  have comparisonYX : (comparisonWord I H (S.wordObject [q, p])).hom ≍
      (DualitySignature.FreeRigid.wordIso K J.ribbonEvaluation
        (transportedColorComparison I H) (Y ⊗ X).as).hom := by
    dsimp only [comparisonWord]
    rw [wYX]
  have left := heq_comp (congrArg K.obj tXY) (congrArg K.obj tYX)
    (congrArg J.ribbonEvaluation.obj tYX) (heq_of_eq image) comparisonYX
  have right := heq_comp (congrArg K.obj tXY) (congrArg J.ribbonEvaluation.obj tXY)
    (congrArg J.ribbonEvaluation.obj tYX) comparisonXY (heq_of_eq targetImage)
  have square := wordIso_hom_comp_signed_braiding K J.ribbonEvaluation
    (transportedColorComparison I H) positive X Y
  exact eq_of_heq (left.trans ((heq_of_eq square).trans right.symm))

private theorem evaluationTwist (I : S.couponSignature.Interpretation C)
    (positive : Bool) (p : RibbonPort S.Color) :
    I.ribbonEvaluation.map (S.twist positive p) =
      if positive then BalancedCategory.twist.hom.app
          (I.ribbonEvaluation.obj (⟨S.wordObject [p]⟩ : S.toDualitySignature.FreeRigid))
        else BalancedCategory.twist.inv.app
          (I.ribbonEvaluation.obj (⟨S.wordObject [p]⟩ : S.toDualitySignature.FreeRigid)) := by
  let e := I.ribbonEvaluation_obj_singleton p
  have hc : eqToHom e ≫ eqToHom e.symm = 𝟙 _ := by
    rw [eqToHom_trans, eqToHom_refl]
  have hn : eqToHom e ≫
      (if positive then BalancedCategory.twist.hom.app
          (RigidObject.eval (fun c : S.toDualitySignature.Obj => I.obj c) p.object)
        else BalancedCategory.twist.inv.app
          (RigidObject.eval (fun c : S.toDualitySignature.Obj => I.obj c) p.object)) =
      (if positive then BalancedCategory.twist.hom.app
          (I.ribbonEvaluation.obj (⟨S.wordObject [p]⟩ : S.toDualitySignature.FreeRigid))
        else BalancedCategory.twist.inv.app
          (I.ribbonEvaluation.obj (⟨S.wordObject [p]⟩ : S.toDualitySignature.FreeRigid))) ≫
        eqToHom e := by
    cases positive with
    | false => exact BalancedCategory.twist.inv.naturality (eqToHom e)
    | true => exact BalancedCategory.twist.hom.naturality (eqToHom e)
  refine (I.ribbonEvaluation_map_twist positive p).trans ?_
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ eqToHom e.symm) hn).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) hc).trans (Category.comp_id _))))

private theorem twistGeneratorCompatibility
    (I : S.couponSignature.Interpretation C) (H : C ⥤ D) [H.Monoidal]
    (hθ : ∀ X : C, H.map (BalancedCategory.twist.hom.app X) =
      BalancedCategory.twist.hom.app (H.obj X)) (positive : Bool) (p : RibbonPort S.Color) :
    (I.ribbonEvaluation ⋙ H).map (S.twist positive p) ≫
        (comparisonWord I H (S.wordObject [p])).hom =
      (comparisonWord I H (S.wordObject [p])).hom ≫
        (transportedInterpretation I H).ribbonEvaluation.map (S.twist positive p) := by
  let J := transportedInterpretation I H
  let A := I.ribbonEvaluation.obj
    (⟨S.wordObject [p]⟩ : S.toDualitySignature.FreeRigid)
  have hInverse : H.map (BalancedCategory.twist.inv.app A) =
      BalancedCategory.twist.inv.app (H.obj A) := by
    apply (cancel_epi (H.map (BalancedCategory.twist.hom.app A))).1
    rw [← H.map_comp, Iso.hom_inv_id_app, H.map_id, hθ]
    exact (Iso.hom_inv_id_app BalancedCategory.twist (H.obj A)).symm
  have hH : H.map (I.ribbonEvaluation.map (S.twist positive p)) =
      if positive then BalancedCategory.twist.hom.app (H.obj A)
        else BalancedCategory.twist.inv.app (H.obj A) := by
    refine (congrArg H.map (evaluationTwist I positive p)).trans ?_
    cases positive with
    | false => exact hInverse
    | true => exact hθ A
  have hn :
      (if positive then BalancedCategory.twist.hom.app (H.obj A)
        else BalancedCategory.twist.inv.app (H.obj A)) ≫
          (comparisonWord I H (S.wordObject [p])).hom =
      (comparisonWord I H (S.wordObject [p])).hom ≫
        (if positive then BalancedCategory.twist.hom.app
            (J.ribbonEvaluation.obj (⟨S.wordObject [p]⟩ : S.toDualitySignature.FreeRigid))
          else BalancedCategory.twist.inv.app
            (J.ribbonEvaluation.obj
              (⟨S.wordObject [p]⟩ : S.toDualitySignature.FreeRigid))) := by
    cases positive with
    | false => exact (BalancedCategory.twist.inv.naturality
        (comparisonWord I H (S.wordObject [p])).hom).symm
    | true => exact (BalancedCategory.twist.hom.naturality
        (comparisonWord I H (S.wordObject [p])).hom).symm
  change H.map (I.ribbonEvaluation.map (S.twist positive p)) ≫
      (comparisonWord I H (S.wordObject [p])).hom =
    (comparisonWord I H (S.wordObject [p])).hom ≫ J.ribbonEvaluation.map (S.twist positive p)
  exact (congrArg (· ≫ (comparisonWord I H (S.wordObject [p])).hom) hH).trans
    (hn.trans (congrArg ((comparisonWord I H (S.wordObject [p])).hom ≫ ·)
      (evaluationTwist J positive p).symm))

omit [BraidedCategory D] [BalancedCategory D] [PivotalCategory D] in
private theorem wordComparison_rightDual_hom
    (F G : S.toDualitySignature.FreeRigid ⥤ D) [F.Monoidal] [G.Monoidal]
    (e : ∀ c : S.Color, F.obj (DualitySignature.FreeRigid.of c) ≅
      G.obj (DualitySignature.FreeRigid.of c)) (X : RigidObject S.Color) :
    (DualitySignature.FreeRigid.wordIso F G e X.rightDual).hom =
      (F.mapRightDualIso (⟨X⟩ : S.toDualitySignature.FreeRigid)).hom ≫
        (DualitySignature.FreeRigid.wordIso F G e X).invᘁ ≫
          (G.mapRightDualIso (⟨X⟩ : S.toDualitySignature.FreeRigid)).inv := by
  have hi := congrArg Iso.inv
    (DualitySignature.FreeRigid.wordIso_eq_mapWordIso F G e X)
  rw [Iso.trans_inv, Iso.trans_inv, Iso.symm_inv] at hi
  rw [DualitySignature.FreeRigid.wordIso_eq_mapWordIso, Iso.trans_hom, Iso.trans_hom,
    Iso.symm_hom, DualitySignature.FreeRigid.mapWordIso_rightDual_hom,
    DualitySignature.FreeRigid.mapWordIso_rightDual_inv, RigidObject.evalIso_rightDual,
    Iso.rightAdjointMate_hom, Iso.symm_hom]
  rw [hi, comp_rightAdjointMate, comp_rightAdjointMate]
  let a := (F.mapRightDualIso (⟨X⟩ : S.toDualitySignature.FreeRigid)).hom
  let b := CategoryTheory.rightAdjointMate
    (DualitySignature.FreeRigid.mapWordIso F X).inv
  let c := CategoryTheory.rightAdjointMate (RigidObject.evalIso e X).inv
  let d := CategoryTheory.rightAdjointMate
    (DualitySignature.FreeRigid.mapWordIso G X).hom
  let z := (G.mapRightDualIso (⟨X⟩ : S.toDualitySignature.FreeRigid)).inv
  exact (Category.assoc a b (c ≫ d ≫ z)).trans
    (congrArg (a ≫ ·)
      ((Category.assoc b (c ≫ d) z).trans
        (congrArg (b ≫ ·) (Category.assoc c d z))).symm)

omit [BraidedCategory D] [BalancedCategory D] [PivotalCategory D] in
private theorem wordComparison_bidual_hom
    (F G : S.toDualitySignature.FreeRigid ⥤ D) [F.Monoidal] [G.Monoidal]
    (e : ∀ c : S.Color, F.obj (DualitySignature.FreeRigid.of c) ≅
      G.obj (DualitySignature.FreeRigid.of c)) (X : RigidObject S.Color) :
    (DualitySignature.FreeRigid.wordIso F G e X.rightDual.rightDual).hom =
      (F.mapDoubleRightDualIso (⟨X⟩ : S.toDualitySignature.FreeRigid)).hom ≫
        (DualitySignature.FreeRigid.wordIso F G e X).homᘁᘁ ≫
          (G.mapDoubleRightDualIso (⟨X⟩ : S.toDualitySignature.FreeRigid)).inv := by
  have he : DualitySignature.FreeRigid.wordIso F G e X.rightDual =
      F.mapRightDualIso (⟨X⟩ : S.toDualitySignature.FreeRigid) ≪≫
        (DualitySignature.FreeRigid.wordIso F G e X).symm.rightAdjointMate ≪≫
          (G.mapRightDualIso (⟨X⟩ : S.toDualitySignature.FreeRigid)).symm := by
    apply Iso.ext
    rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom,
      Iso.rightAdjointMate_hom, Iso.symm_hom]
    exact wordComparison_rightDual_hom F G e X
  have hi := congrArg Iso.inv he
  rw [Iso.trans_inv, Iso.trans_inv, Iso.symm_inv,
    Iso.rightAdjointMate_inv, Iso.symm_inv] at hi
  have h := wordComparison_rightDual_hom F G e X.rightDual
  rw [hi, comp_rightAdjointMate, comp_rightAdjointMate] at h
  rw [CategoryTheory.Functor.mapDoubleRightDualIso_hom,
    CategoryTheory.Functor.mapDoubleRightDualIso_inv]
  simpa only [Category.assoc, DualitySignature.FreeRigid.mk_rightDual] using h

omit [BraidedCategory C] [BalancedCategory C] [PivotalCategory C] in
private theorem nativeFormalComparison_bidual_hom
    (F : S.toDualitySignature.FreeRigid ⥤ C) [F.Monoidal]
    (f : S.Color → C) (e : ∀ c : S.Color, F.obj (DualitySignature.FreeRigid.of c) ≅ f c)
    (X : RigidObject S.Color) :
    (DualitySignature.FreeRigid.mapWordIso F X.rightDual.rightDual ≪≫
        RigidObject.evalIso e X.rightDual.rightDual).hom =
      (F.mapDoubleRightDualIso (⟨X⟩ : S.toDualitySignature.FreeRigid)).hom ≫
        (DualitySignature.FreeRigid.mapWordIso F X ≪≫ RigidObject.evalIso e X).homᘁᘁ := by
  have hmap : (DualitySignature.FreeRigid.mapWordIso F X.rightDual.rightDual).hom =
      (F.mapDoubleRightDualIso (⟨X⟩ : S.toDualitySignature.FreeRigid)).hom ≫
        (DualitySignature.FreeRigid.mapWordIso F X).homᘁᘁ := by
    have first := DualitySignature.FreeRigid.mapWordIso_rightDual_hom F X.rightDual
    have inverse := DualitySignature.FreeRigid.mapWordIso_rightDual_inv F X
    have mated := (congrArg
      (fun k : RigidObject.eval (fun a => F.obj (DualitySignature.FreeRigid.of a))
          X.rightDual ⟶ F.obj (⟨X.rightDual⟩ : S.toDualitySignature.FreeRigid) => kᘁ)
        inverse).trans
          (comp_rightAdjointMate
            (f := (DualitySignature.FreeRigid.mapWordIso F X).homᘁ)
            (g := (F.mapRightDualIso (⟨X⟩ : S.toDualitySignature.FreeRigid)).inv))
    have bidual := CategoryTheory.Functor.mapDoubleRightDualIso_hom (F := F)
      (⟨X⟩ : S.toDualitySignature.FreeRigid)
    exact first.trans
      ((congrArg ((F.mapRightDualIso
        (⟨X.rightDual⟩ : S.toDualitySignature.FreeRigid)).hom ≫ ·) mated).trans
          ((Category.assoc _ _ _).symm.trans
            (congrArg (· ≫ (DualitySignature.FreeRigid.mapWordIso F X).homᘁᘁ)
              bidual.symm)))
  have heval : (RigidObject.evalIso e X.rightDual.rightDual).hom =
      (RigidObject.evalIso e X).homᘁᘁ := by
    have outer := (congrArg Iso.hom (RigidObject.evalIso_rightDual e X.rightDual)).trans
      ((Iso.rightAdjointMate_hom (RigidObject.evalIso e X.rightDual).symm).trans
        (congrArg CategoryTheory.rightAdjointMate
          (Iso.symm_hom (RigidObject.evalIso e X.rightDual))))
    have inverse := (congrArg Iso.inv (RigidObject.evalIso_rightDual e X)).trans
      ((Iso.rightAdjointMate_inv (RigidObject.evalIso e X).symm).trans
        (congrArg CategoryTheory.rightAdjointMate (Iso.symm_inv (RigidObject.evalIso e X))))
    exact outer.trans (congrArg
      (fun k : RigidObject.eval f X.rightDual ⟶
        RigidObject.eval (fun a => F.obj (DualitySignature.FreeRigid.of a)) X.rightDual =>
          kᘁ) inverse)
  have hmate : ((DualitySignature.FreeRigid.mapWordIso F X).hom ≫
      (RigidObject.evalIso e X).hom)ᘁᘁ =
      (DualitySignature.FreeRigid.mapWordIso F X).homᘁᘁ ≫
        (RigidObject.evalIso e X).homᘁᘁ := by
    rw [comp_rightAdjointMate, comp_rightAdjointMate]
  rw [Iso.trans_hom, hmap, heval, Iso.trans_hom]
  exact (Category.assoc _ _ _).trans
    (congrArg ((F.mapDoubleRightDualIso (⟨X⟩ : S.toDualitySignature.FreeRigid)).hom ≫ ·)
      hmate.symm)

/-- The chosen bidual data transports the actual evaluated colour equality. -/
private theorem evaluatedColorBidualComparison
    (I : S.couponSignature.Interpretation C) (c : S.Color) :
    (I.ribbonEvaluation.mapDoubleRightDualIso
      (DualitySignature.FreeRigid.of c : S.toDualitySignature.FreeRigid)).hom ≫
        (I.evaluationColor c).homᘁᘁ =
      eqToHom (I.ribbonEvaluation_obj_of_rightDual_rightDual c) := by
  have h := nativeFormalComparison_bidual_hom I.ribbonEvaluation
    (fun c : S.Color => I.obj c) (I.evaluationColor) (RigidObject.of c)
  have h0 : (DualitySignature.FreeRigid.mapWordIso I.ribbonEvaluation (RigidObject.of c) ≪≫
      RigidObject.evalIso (I.evaluationColor) (RigidObject.of c)).hom =
        (I.evaluationColor c).hom := by
    have hm := congrArg Iso.hom
      (DualitySignature.FreeRigid.mapWordIso_of I.ribbonEvaluation c)
    have he := congrArg Iso.hom (RigidObject.evalIso_of (I.evaluationColor) c)
    exact (Iso.trans_hom _ _).trans
      ((congrArg₂ (· ≫ ·) hm he).trans
        ((congrArg (· ≫ (I.evaluationColor c).hom) (Iso.refl_hom _)).trans
          (Category.id_comp _)))
  have h2 : (DualitySignature.FreeRigid.mapWordIso I.ribbonEvaluation
      (RigidObject.of c).rightDual.rightDual ≪≫
        RigidObject.evalIso (I.evaluationColor) (RigidObject.of c).rightDual.rightDual).hom =
          eqToHom (I.ribbonEvaluation_obj_of_rightDual_rightDual c) := by
    have hc := congrArg Iso.hom
      (I.ribbonEvaluation_mapWordIso_trans_evalIso_evaluationColor
        (RigidObject.of c).rightDual.rightDual)
    have hp : I.ribbonEvaluation_obj_mk (RigidObject.of c).rightDual.rightDual =
        I.ribbonEvaluation_obj_of_rightDual_rightDual c := Subsingleton.elim _ _
    exact hc.trans ((congrArg (fun h => (eqToIso h).hom) hp).trans (eqToIso.hom _))
  exact (h.trans (congrArg
    ((I.ribbonEvaluation.mapDoubleRightDualIso
      (DualitySignature.FreeRigid.of c : S.toDualitySignature.FreeRigid)).hom ≫ ·)
        (congrArg (fun k : I.ribbonEvaluation.obj (DualitySignature.FreeRigid.of c) ⟶
          I.obj c => kᘁᘁ) h0))).symm.trans h2

/-- The pivotal coupon has the structural pivotal image, with its endpoint casts retained
heterogeneously. The evaluator remains opaque. -/
private theorem evaluationPivotal_structural_heq
    (I : S.couponSignature.Interpretation C) (c : S.Color) :
    I.ribbonEvaluation.map (S.pivotal true c) ≍
      (pivotalIsoApp (I.ribbonEvaluation.obj (DualitySignature.FreeRigid.of c))).hom ≫
        (I.ribbonEvaluation.mapDoubleRightDualIso
          (DualitySignature.FreeRigid.of c : S.toDualitySignature.FreeRigid)).inv := by
  let A : S.toDualitySignature.FreeRigid := DualitySignature.FreeRigid.of c
  let e0 := ((congrArg I.ribbonEvaluation.obj (S.mk_wordObject_forward c)).symm.trans
    (I.ribbonEvaluation_obj_forward c))
  let e2 := I.ribbonEvaluation_obj_of_rightDual_rightDual c
  have hk := evaluatedColorBidualComparison I c
  have hc : (I.ribbonEvaluation.mapDoubleRightDualIso A).inv ≫ eqToHom e2 =
      (I.evaluationColor c).homᘁᘁ := by
    dsimp only [A]
    let k := I.ribbonEvaluation.mapDoubleRightDualIso
      (DualitySignature.FreeRigid.of c : S.toDualitySignature.FreeRigid)
    have hCanon : k.inv ≫ eqToHom (I.ribbonEvaluation_obj_of_rightDual_rightDual c) =
        (I.evaluationColor c).homᘁᘁ := by
      have h := congrArg (k.inv ≫ ·) hk
      exact h.symm.trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ (I.evaluationColor c).homᘁᘁ) (Iso.inv_hom_id k)).trans
            (Category.id_comp _)))
    have hp : I.ribbonEvaluation_obj_of_rightDual_rightDual c = e2 :=
      Subsingleton.elim _ _
    exact (congrArg (k.inv ≫ ·) (congrArg eqToHom hp).symm).trans hCanon
  have hColor : (I.evaluationColor c).hom = eqToHom e0 := by
    rw [I.evaluationColor_def c, eqToIso.hom]
  have hn := pivotalIsoApp_hom_naturality (I.evaluationColor c).hom
  have hs : (pivotalIsoApp (I.ribbonEvaluation.obj A)).hom ≫
      (I.ribbonEvaluation.mapDoubleRightDualIso A).inv =
        eqToHom e0 ≫ (pivotalIsoApp (I.obj c)).hom ≫ eqToHom e2.symm := by
    apply (cancel_mono (eqToHom e2)).1
    have hLeft : ((pivotalIsoApp (I.ribbonEvaluation.obj A)).hom ≫
        (I.ribbonEvaluation.mapDoubleRightDualIso A).inv) ≫ eqToHom e2 =
          eqToHom e0 ≫ (pivotalIsoApp (I.obj c)).hom :=
      (Category.assoc _ _ _).trans
        ((congrArg ((pivotalIsoApp (I.ribbonEvaluation.obj A)).hom ≫ ·) hc).trans
          (hn.symm.trans (congrArg (· ≫ (pivotalIsoApp (I.obj c)).hom) hColor)))
    have he : eqToHom e2.symm ≫ eqToHom e2 = 𝟙 _ := by
      rw [eqToHom_trans, eqToHom_refl]
    have hRight : (eqToHom e0 ≫ (pivotalIsoApp (I.obj c)).hom ≫ eqToHom e2.symm) ≫
        eqToHom e2 = eqToHom e0 ≫ (pivotalIsoApp (I.obj c)).hom := by
      simpa only [Category.assoc, Category.comp_id] using
        congrArg (fun k => eqToHom e0 ≫ (pivotalIsoApp (I.obj c)).hom ≫ k) he
    exact hLeft.trans hRight.symm
  have hActual := (conj_eqToHom_iff_heq _ _
    (I.ribbonEvaluation_obj_forward c) e2).1 (I.ribbonEvaluation_map_pivotal_positive c)
  have hStructural := (conj_eqToHom_iff_heq _ _ e0 e2).1 hs
  exact hActual.trans hStructural.symm

omit [BraidedCategory C] [BalancedCategory C] [BraidedCategory D] [BalancedCategory D] in
/-- The native bidual comparison of the composite transports the chosen pivotal image. -/
private theorem mappedPivotal_structural
    (F : S.toDualitySignature.FreeRigid ⥤ C) [F.Monoidal]
    (H : C ⥤ D) [H.Monoidal]
    (hφ : ∀ A : C, H.map (pivotalIsoApp A).hom ≫
      (H.mapDoubleRightDualIso A).hom = (pivotalIsoApp (H.obj A)).hom)
    (X : S.toDualitySignature.FreeRigid) :
    H.map ((pivotalIsoApp (F.obj X)).hom ≫ (F.mapDoubleRightDualIso X).inv) =
      (pivotalIsoApp ((F ⋙ H).obj X)).hom ≫
        ((F ⋙ H).mapDoubleRightDualIso X).inv := by
  let k := F.mapDoubleRightDualIso X
  let h := H.mapDoubleRightDualIso (F.obj X)
  let q := (F ⋙ H).mapDoubleRightDualIso X
  let p := (pivotalIsoApp (F.obj X)).hom
  have hq : q.hom = H.map k.hom ≫ h.hom := by
    have e := congrArg Iso.hom (CategoryTheory.Functor.mapDoubleRightDualIso_comp (F := F) H X)
    simpa only [Iso.trans_hom, CategoryTheory.Functor.mapIso_hom] using e
  have hk : (p ≫ k.inv) ≫ k.hom = p := by
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hLeft : H.map (p ≫ k.inv) ≫ q.hom = (pivotalIsoApp (H.obj (F.obj X))).hom := by
    calc
      _ = (H.map (p ≫ k.inv) ≫ H.map k.hom) ≫ h.hom :=
        (congrArg (H.map (p ≫ k.inv) ≫ ·) hq).trans (Category.assoc _ _ _).symm
      _ = H.map ((p ≫ k.inv) ≫ k.hom) ≫ h.hom :=
        congrArg (· ≫ h.hom) (H.map_comp _ _).symm
      _ = H.map p ≫ h.hom := congrArg (fun f => H.map f ≫ h.hom) hk
      _ = _ := hφ (F.obj X)
  have hRight : ((pivotalIsoApp ((F ⋙ H).obj X)).hom ≫ q.inv) ≫ q.hom =
      (pivotalIsoApp ((F ⋙ H).obj X)).hom := by
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  apply (cancel_mono q.hom).1
  exact hLeft.trans hRight.symm

omit [MonoidalCategory C] [RigidCategory C] [BraidedCategory C] [BalancedCategory C]
  [PivotalCategory C] [MonoidalCategory D] [RigidCategory D] [BraidedCategory D]
  [BalancedCategory D] [PivotalCategory D] in
/-- Mapping a heterogeneous equality retains its two actual object equalities. -/
private theorem map_hom_heq (H : C ⥤ D) {A A' B B' : C}
    (hA : A = A') (hB : B = B') {f : A ⟶ B} {g : A' ⟶ B'} (h : f ≍ g) :
    H.map f ≍ H.map g := by
  cases hA
  cases hB
  exact heq_of_eq (congrArg H.map (eq_of_heq h))

omit [BraidedCategory C] [BalancedCategory C] in
/-- The actual chosen pivotal comparison followed by the native inverse bidual comparison. -/
private def structuralPivotalIso (F : S.toDualitySignature.FreeRigid ⥤ C) [F.Monoidal]
    (X : S.toDualitySignature.FreeRigid) : F.obj X ≅ F.obj Xᘁᘁ :=
  pivotalIsoApp (F.obj X) ≪≫ (F.mapDoubleRightDualIso X).symm

omit [BraidedCategory C] [BalancedCategory C] in
private theorem structuralPivotalIso_hom
    (F : S.toDualitySignature.FreeRigid ⥤ C) [F.Monoidal]
    (X : S.toDualitySignature.FreeRigid) :
    (structuralPivotalIso F X).hom =
      (pivotalIsoApp (F.obj X)).hom ≫ (F.mapDoubleRightDualIso X).inv := by
  dsimp only [structuralPivotalIso]
  exact (Iso.trans_hom _ _).trans
    (congrArg ((pivotalIsoApp (F.obj X)).hom ≫ ·) (Iso.symm_hom _))

omit [MonoidalCategory C] [RigidCategory C] [BraidedCategory C] [BalancedCategory C]
  [PivotalCategory C] in
private theorem iso_inverse_heq {A A' B B' : C} (hA : A = A') (hB : B = B')
    (f : A ≅ B) (g : A' ≅ B') (h : f.hom ≍ g.hom) : f.inv ≍ g.inv := by
  cases hA
  cases hB
  have e : f = g := Iso.ext (eq_of_heq h)
  exact heq_of_eq (congrArg Iso.inv e)

/-- The positive generator has the hom of the actual structural pivotal Iso. -/
private theorem evaluationPivotal_positive_iso_heq
    (I : S.couponSignature.Interpretation C) (c : S.Color) :
    I.ribbonEvaluation.map (S.pivotal true c) ≍
      (structuralPivotalIso I.ribbonEvaluation (DualitySignature.FreeRigid.of c)).hom := by
  exact (evaluationPivotal_structural_heq I c).trans
    (heq_of_eq (structuralPivotalIso_hom I.ribbonEvaluation
      (DualitySignature.FreeRigid.of c)).symm)

/-- The negative generator has its actual inverse, through both public endpoint equalities. -/
private theorem evaluationPivotal_negative_iso_heq
    (I : S.couponSignature.Interpretation C) (c : S.Color) :
    I.ribbonEvaluation.map (S.pivotal false c) ≍
      (structuralPivotalIso I.ribbonEvaluation (DualitySignature.FreeRigid.of c)).inv := by
  let t := structuralPivotalIso I.ribbonEvaluation (DualitySignature.FreeRigid.of c)
  let e0 := ((congrArg I.ribbonEvaluation.obj (S.mk_wordObject_forward c)).symm.trans
    (I.ribbonEvaluation_obj_forward c))
  let e2 := (congrArg I.ribbonEvaluation.obj (S.mk_of_rightDual_rightDual c)).symm.trans
    (I.ribbonEvaluation_obj_of_rightDual_rightDual c)
  have actualPositive := (conj_eqToHom_iff_heq _ _
    (I.ribbonEvaluation_obj_forward c)
    (I.ribbonEvaluation_obj_of_rightDual_rightDual c)).1
      (I.ribbonEvaluation_map_pivotal_positive c)
  have hom : t.hom ≍ (pivotalIsoApp (I.obj c)).hom :=
    (evaluationPivotal_positive_iso_heq I c).symm.trans actualPositive
  have inverse := iso_inverse_heq e0 e2 t (pivotalIsoApp (I.obj c)) hom
  have actualNegative := (conj_eqToHom_iff_heq _ _
    (I.ribbonEvaluation_obj_of_rightDual_rightDual c)
    (I.ribbonEvaluation_obj_forward c)).1 (I.ribbonEvaluation_map_pivotal_negative c)
  exact actualNegative.trans inverse.symm

omit [BraidedCategory C] [BalancedCategory C] [BraidedCategory D] [BalancedCategory D] in
/-- The preservation law identifies actual Iso data through equality of their homs. -/
private theorem mappedStructuralPivotalIso
    (F : S.toDualitySignature.FreeRigid ⥤ C) [F.Monoidal]
    (H : C ⥤ D) [H.Monoidal]
    (hφ : ∀ A : C, H.map (pivotalIsoApp A).hom ≫
      (H.mapDoubleRightDualIso A).hom = (pivotalIsoApp (H.obj A)).hom)
    (X : S.toDualitySignature.FreeRigid) :
    H.mapIso (structuralPivotalIso F X) = structuralPivotalIso (F ⋙ H) X := by
  apply Iso.ext
  rw [CategoryTheory.Functor.mapIso_hom]
  exact (congrArg H.map (structuralPivotalIso_hom F X)).trans
    ((mappedPivotal_structural F H hφ X).trans
      (structuralPivotalIso_hom (F ⋙ H) X).symm)

omit [MonoidalCategory C] [RigidCategory C] [BraidedCategory C] [BalancedCategory C]
  [PivotalCategory C] in
private theorem evaluatedPivotal_source (F : S.toDualitySignature.FreeRigid ⥤ C)
    (positive : Bool) (c : S.Color) :
    F.obj (⟨(RibbonSignature.Generator.pivotal (S := S) positive c).sourceObject⟩ :
      S.toDualitySignature.FreeRigid) =
        if positive then F.obj (DualitySignature.FreeRigid.of c)
        else F.obj (DualitySignature.FreeRigid.of c : S.toDualitySignature.FreeRigid)ᘁᘁ := by
  cases positive with
  | false =>
    exact congrArg F.obj
      ((congrArg (fun X : RigidObject S.Color => (⟨X⟩ : S.toDualitySignature.FreeRigid))
        (RibbonSignature.Generator.sourceObject_pivotal_negative (S := S) c)).trans
          (S.mk_of_rightDual_rightDual c))
  | true =>
    exact congrArg (fun X : RigidObject S.Color =>
      F.obj (⟨X⟩ : S.toDualitySignature.FreeRigid))
        (RibbonSignature.Generator.sourceObject_pivotal_positive (S := S) c)

omit [MonoidalCategory C] [RigidCategory C] [BraidedCategory C] [BalancedCategory C]
  [PivotalCategory C] in
private theorem evaluatedPivotal_target (F : S.toDualitySignature.FreeRigid ⥤ C)
    (positive : Bool) (c : S.Color) :
    F.obj (⟨(RibbonSignature.Generator.pivotal (S := S) positive c).targetObject⟩ :
      S.toDualitySignature.FreeRigid) =
        if positive then F.obj (DualitySignature.FreeRigid.of c : S.toDualitySignature.FreeRigid)ᘁᘁ
        else F.obj (DualitySignature.FreeRigid.of c) := by
  cases positive with
  | false =>
    exact congrArg (fun X : RigidObject S.Color =>
      F.obj (⟨X⟩ : S.toDualitySignature.FreeRigid))
        (RibbonSignature.Generator.targetObject_pivotal_negative (S := S) c)
  | true =>
    exact congrArg F.obj
      ((congrArg (fun X : RigidObject S.Color => (⟨X⟩ : S.toDualitySignature.FreeRigid))
        (RibbonSignature.Generator.targetObject_pivotal_positive (S := S) c)).trans
          (S.mk_of_rightDual_rightDual c))

omit [BraidedCategory D] [BalancedCategory D] in
/-- A single structural pivotal square before the full natural isomorphism is available. -/
private theorem wordComparison_pivotalSquare
    (F G : S.toDualitySignature.FreeRigid ⥤ D) [F.Monoidal] [G.Monoidal]
    (e : ∀ c : S.Color, F.obj (DualitySignature.FreeRigid.of c) ≅
      G.obj (DualitySignature.FreeRigid.of c)) (X : RigidObject S.Color) :
    (structuralPivotalIso F (⟨X⟩ : S.toDualitySignature.FreeRigid)).hom ≫
        (DualitySignature.FreeRigid.wordIso F G e X.rightDual.rightDual).hom =
      (DualitySignature.FreeRigid.wordIso F G e X).hom ≫
        (structuralPivotalIso G (⟨X⟩ : S.toDualitySignature.FreeRigid)).hom := by
  let U : S.toDualitySignature.FreeRigid := ⟨X⟩
  let σ := DualitySignature.FreeRigid.wordIso F G e X
  let k := F.mapDoubleRightDualIso U
  let l := G.mapDoubleRightDualIso U
  let p := (pivotalIsoApp (F.obj U)).hom
  have cancel : (p ≫ k.inv) ≫ k.hom = p :=
    (Category.assoc _ _ _).trans
      ((congrArg (p ≫ ·) (Iso.inv_hom_id k)).trans (Category.comp_id _))
  have word := wordComparison_bidual_hom F G e X
  have left : (structuralPivotalIso F U).hom ≫
      (DualitySignature.FreeRigid.wordIso F G e X.rightDual.rightDual).hom =
        p ≫ σ.homᘁᘁ ≫ l.inv :=
    (congrArg₂ (· ≫ ·) (structuralPivotalIso_hom F U) word).trans
      ((Category.assoc (p ≫ k.inv) k.hom (σ.homᘁᘁ ≫ l.inv)).symm.trans
        (congrArg (· ≫ σ.homᘁᘁ ≫ l.inv) cancel))
  have natural := pivotalIsoApp_hom_naturality σ.hom
  have right : p ≫ σ.homᘁᘁ ≫ l.inv =
      σ.hom ≫ (structuralPivotalIso G U).hom :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ l.inv) natural.symm).trans
        ((Category.assoc _ _ _).trans
          (congrArg (σ.hom ≫ ·) (structuralPivotalIso_hom G U).symm)))
  exact left.trans right

omit [MonoidalCategory D] [RigidCategory D] [BraidedCategory D] [BalancedCategory D]
  [PivotalCategory D] in
private theorem inverseIsoSquare {A B A' B' : D}
    (f : A ≅ B) (g : A' ≅ B') (σ : A ≅ A') (τ : B ≅ B')
    (square : f.hom ≫ τ.hom = σ.hom ≫ g.hom) :
    f.inv ≫ σ.hom = τ.hom ≫ g.inv := by
  apply (cancel_epi f.hom).1
  have left : f.hom ≫ (f.inv ≫ σ.hom) = σ.hom :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ σ.hom) (Iso.hom_inv_id f)).trans (Category.id_comp _))
  have right : f.hom ≫ (τ.hom ≫ g.inv) = σ.hom :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ g.inv) square).trans
        ((Category.assoc _ _ _).trans
          ((congrArg (σ.hom ≫ ·) (Iso.hom_inv_id g)).trans (Category.comp_id _))))
  exact left.trans right.symm

theorem pivotalGeneratorCompatibility_positive
    (I : S.couponSignature.Interpretation C) (H : C ⥤ D) [H.Monoidal]
    (hφ : ∀ A : C, H.map (pivotalIsoApp A).hom ≫
      (H.mapDoubleRightDualIso A).hom = (pivotalIsoApp (H.obj A)).hom)
    (c : S.Color) :
    (I.ribbonEvaluation ⋙ H).map (S.pivotal true c) ≫
        (comparisonWord I H (RigidObject.of c).rightDual.rightDual).hom =
      (comparisonWord I H (RigidObject.of c)).hom ≫
        (transportedInterpretation I H).ribbonEvaluation.map (S.pivotal true c) := by
  let F := I.ribbonEvaluation ⋙ H
  let G := (transportedInterpretation I H).ribbonEvaluation
  let X : S.toDualitySignature.FreeRigid := DualitySignature.FreeRigid.of c
  let σ := comparisonWord I H (RigidObject.of c)
  have hF : F.map (S.pivotal true c) ≍
      (pivotalIsoApp (F.obj X)).hom ≫ (F.mapDoubleRightDualIso X).inv := by
    have image := evaluationPivotal_structural_heq I c
    have mapped := map_hom_heq H rfl
      (congrArg I.ribbonEvaluation.obj (S.mk_of_rightDual_rightDual c)) image
    exact mapped.trans
      (heq_of_eq (mappedPivotal_structural I.ribbonEvaluation H hφ X))
  have hG := evaluationPivotal_structural_heq (transportedInterpretation I H) c
  have hs : ((pivotalIsoApp (F.obj X)).hom ≫ (F.mapDoubleRightDualIso X).inv) ≫
      (comparisonWord I H (RigidObject.of c).rightDual.rightDual).hom =
        σ.hom ≫ ((pivotalIsoApp (G.obj X)).hom ≫ (G.mapDoubleRightDualIso X).inv) := by
    have square := wordComparison_pivotalSquare F G
      (transportedColorComparison I H) (RigidObject.of c)
    exact (congrArg (· ≫ (comparisonWord I H (RigidObject.of c).rightDual.rightDual).hom)
      (structuralPivotalIso_hom F X).symm).trans
        (square.trans (congrArg (σ.hom ≫ ·) (structuralPivotalIso_hom G X)))
  exact eq_of_heq ((heq_comp rfl rfl rfl hF (HEq.refl _)).trans
    ((heq_of_eq hs).trans (heq_comp rfl rfl rfl (HEq.refl _) hG).symm))

private theorem evaluationPivotal_hom_inv (I : S.couponSignature.Interpretation C) (c : S.Color) :
    I.ribbonEvaluation.map (S.pivotal true c) ≫
      I.ribbonEvaluation.map (S.pivotal false c) =
        𝟙 (I.ribbonEvaluation.obj
          (DualitySignature.FreeRigid.of c : S.toDualitySignature.FreeRigid)) := by
  let t := structuralPivotalIso I.ribbonEvaluation (DualitySignature.FreeRigid.of c)
  have positive := evaluationPivotal_positive_iso_heq I c
  have negative := evaluationPivotal_negative_iso_heq I c
  have images := heq_comp (evaluatedPivotal_source I.ribbonEvaluation true c)
    (evaluatedPivotal_target I.ribbonEvaluation true c)
    (evaluatedPivotal_target I.ribbonEvaluation false c) positive negative
  exact eq_of_heq (images.trans (heq_of_eq (Iso.hom_inv_id t)))

theorem pivotalGeneratorCompatibility_negative
    (I : S.couponSignature.Interpretation C) (H : C ⥤ D) [H.Monoidal]
    (hφ : ∀ A : C, H.map (pivotalIsoApp A).hom ≫
      (H.mapDoubleRightDualIso A).hom = (pivotalIsoApp (H.obj A)).hom)
    (c : S.Color) :
    (I.ribbonEvaluation ⋙ H).map (S.pivotal false c) ≫
        (comparisonWord I H (RigidObject.of c)).hom =
      (comparisonWord I H (RigidObject.of c).rightDual.rightDual).hom ≫
        (transportedInterpretation I H).ribbonEvaluation.map (S.pivotal false c) := by
  let F := I.ribbonEvaluation ⋙ H
  let G := (transportedInterpretation I H).ribbonEvaluation
  let X : S.toDualitySignature.FreeRigid := DualitySignature.FreeRigid.of c
  let f := structuralPivotalIso F X
  let g := structuralPivotalIso G X
  let σ := comparisonWord I H (RigidObject.of c)
  let τ := comparisonWord I H (RigidObject.of c).rightDual.rightDual
  have hF : F.map (S.pivotal false c) ≍ f.inv := by
    have mapped := map_hom_heq H (evaluatedPivotal_source I.ribbonEvaluation false c)
      (evaluatedPivotal_target I.ribbonEvaluation false c)
        (evaluationPivotal_negative_iso_heq I c)
    have actual := congrArg Iso.inv (mappedStructuralPivotalIso I.ribbonEvaluation H hφ X)
    have hmap : H.map (structuralPivotalIso I.ribbonEvaluation X).inv = f.inv := by
      rw [← CategoryTheory.Functor.mapIso_inv]
      exact actual
    exact mapped.trans (heq_of_eq hmap)
  have hG := evaluationPivotal_negative_iso_heq (transportedInterpretation I H) c
  have square : f.inv ≫ σ.hom = τ.hom ≫ g.inv :=
    inverseIsoSquare f g σ τ
      (wordComparison_pivotalSquare F G (transportedColorComparison I H) (RigidObject.of c))
  have left := heq_comp (evaluatedPivotal_source F false c)
    (evaluatedPivotal_target F false c) rfl hF (HEq.refl σ.hom)
  have right := heq_comp (congrArg F.obj (S.mk_of_rightDual_rightDual c))
    (congrArg G.obj (S.mk_of_rightDual_rightDual c))
    (evaluatedPivotal_target G false c) (HEq.refl τ.hom) hG
  exact eq_of_heq (left.trans ((heq_of_eq square).trans right.symm))

-- Typed coupon Iso algebra.
omit [MonoidalCategory D] [RigidCategory D] [BraidedCategory D] [BalancedCategory D]
  [PivotalCategory D] in
private theorem couponIsoSquare {A B A' B' E E' U V : D}
    (a : A ≅ B) (a' : A' ≅ B') (d : A ≅ E) (d' : A' ≅ E')
    (e : U ≅ E) (e' : V ≅ E') (k : B ⟶ B') :
    (a.hom ≫ k ≫ a'.inv) ≫ (d' ≪≫ e'.symm).hom =
      (d ≪≫ e.symm).hom ≫
        (e.hom ≫ (a.symm ≪≫ d).inv ≫ k ≫ (a'.symm ≪≫ d').hom ≫ e'.inv) := by
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]

omit [MonoidalCategory D] [RigidCategory D] [BraidedCategory D] [BalancedCategory D]
  [PivotalCategory D] in
private theorem mappedEvaluationCoupon (I : S.couponSignature.Interpretation C)
    (H : C ⥤ D) (g : S.Coupon) :
    H.map (I.ribbonEvaluation.map (S.coupon g)) =
      (H.mapIso (eqToIso (I.ribbonEvaluation_obj_mk (S.wordObject (S.source g))))).hom ≫
        H.map (I.coupon g) ≫
          (H.mapIso (eqToIso (I.ribbonEvaluation_obj_mk (S.wordObject (S.target g))))).inv := by
  have image := congrArg H.map (I.ribbonEvaluation_map_coupon g)
  rw [CategoryTheory.Functor.mapIso_hom, CategoryTheory.Functor.mapIso_inv,
    eqToIso.hom, eqToIso.inv]
  simpa only [H.map_comp] using image

private theorem transportedEvaluationCoupon (I : S.couponSignature.Interpretation C)
    (H : C ⥤ D) [H.Monoidal] (g : S.Coupon) :
    let eS := ribbonEvaluation_obj_transportedInterpretation I H
      (S.wordObject (S.source g));
    let eT := ribbonEvaluation_obj_transportedInterpretation I H
      (S.wordObject (S.target g));
    let w := interpretedWordComparison I H (S.source g);
    let w' := interpretedWordComparison I H (S.target g);
    (transportedInterpretation I H).ribbonEvaluation.map (S.coupon g) =
      (eqToIso eS).hom ≫ (w.inv ≫ H.map (I.coupon g) ≫ w'.hom) ≫ (eqToIso eT).inv := by
  dsimp only
  let J := transportedInterpretation I H
  let w := interpretedWordComparison I H (S.source g)
  let w' := interpretedWordComparison I H (S.target g)
  let k := H.map (I.coupon g)
  let eS := ribbonEvaluation_obj_transportedInterpretation I H
    (S.wordObject (S.source g))
  let eT := ribbonEvaluation_obj_transportedInterpretation I H
    (S.wordObject (S.target g))
  apply eq_of_heq
  have hActual := (conj_eqToHom_iff_heq _ _
    (J.ribbonEvaluation_obj_mk (S.wordObject (S.source g)))
    (J.ribbonEvaluation_obj_mk (S.wordObject (S.target g)))).1
      (J.ribbonEvaluation_map_coupon g)
  have hCoupon : J.coupon g ≍ (w.inv ≫ k ≫ w'.hom) := by
    have h := heq_of_eq (transportedInterpretation_coupon I H g)
    exact h.trans ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _))
  have hCast : (eqToIso eS).hom ≫ (w.inv ≫ k ≫ w'.hom) ≫ (eqToIso eT).inv ≍
      (w.inv ≫ k ≫ w'.hom) := by
    rw [eqToIso.hom, eqToIso.inv]
    exact (eqToHom_comp_heq
      ((w.inv ≫ k ≫ w'.hom) ≫ eqToHom eT.symm) eS).trans
        (comp_eqToHom_heq (w.inv ≫ k ≫ w'.hom) eT.symm)
  exact (hActual.trans hCoupon).trans hCast.symm

private theorem couponGeneratorCompatibility (I : S.couponSignature.Interpretation C)
    (H : C ⥤ D) [H.Monoidal] (g : S.Coupon) :
    H.map (I.ribbonEvaluation.map (S.coupon g)) ≫
        (comparisonWord I H (S.wordObject (S.target g))).hom =
      (comparisonWord I H (S.wordObject (S.source g))).hom ≫
        (transportedInterpretation I H).ribbonEvaluation.map (S.coupon g) := by
  let a := H.mapIso (eqToIso (I.ribbonEvaluation_obj_mk (S.wordObject (S.source g))))
  let a' := H.mapIso (eqToIso (I.ribbonEvaluation_obj_mk (S.wordObject (S.target g))))
  let d := formalComparison I H (S.wordObject (S.source g))
  let d' := formalComparison I H (S.wordObject (S.target g))
  let e := eqToIso (ribbonEvaluation_obj_transportedInterpretation I H
    (S.wordObject (S.source g)))
  let e' := eqToIso (ribbonEvaluation_obj_transportedInterpretation I H
    (S.wordObject (S.target g)))
  let k := H.map (I.coupon g)
  let w := interpretedWordComparison I H (S.source g)
  let w' := interpretedWordComparison I H (S.target g)
  have hs : comparisonWord I H (S.wordObject (S.source g)) = d ≪≫ e.symm :=
    comparisonWord_eq_formal I H _
  have ht : comparisonWord I H (S.wordObject (S.target g)) = d' ≪≫ e'.symm :=
    comparisonWord_eq_formal I H _
  have hi : H.map (I.ribbonEvaluation.map (S.coupon g)) = a.hom ≫ k ≫ a'.inv :=
    mappedEvaluationCoupon I H g
  have hj : (transportedInterpretation I H).ribbonEvaluation.map (S.coupon g) =
      e.hom ≫ (w.inv ≫ k ≫ w'.hom) ≫ e'.inv := transportedEvaluationCoupon I H g
  have left := congrArg₂ (· ≫ ·) hi (congrArg Iso.hom ht)
  have right := congrArg₂ (· ≫ ·) (congrArg Iso.hom hs) hj
  have hw : w = a.symm ≪≫ d := by
    apply Iso.ext
    rw [Iso.trans_hom, Iso.symm_hom]
    exact interpretedWordComparison_hom I H (S.source g)
  have hw' : w' = a'.symm ≪≫ d' := by
    apply Iso.ext
    rw [Iso.trans_hom, Iso.symm_hom]
    exact interpretedWordComparison_hom I H (S.target g)
  have square : (a.hom ≫ k ≫ a'.inv) ≫ (d' ≪≫ e'.symm).hom =
      (d ≪≫ e.symm).hom ≫ (e.hom ≫ (w.inv ≫ k ≫ w'.hom) ≫ e'.inv) := by
    rw [hw, hw']
    simpa only [Category.assoc] using couponIsoSquare a a' d d' e e' k
  exact left.trans (square.trans right.symm)

theorem allGeneratorCompatibility
    (I : S.couponSignature.Interpretation C) (H : C ⥤ D) [H.Braided]
    (hθ : ∀ X : C, H.map (BalancedCategory.twist.hom.app X) =
      BalancedCategory.twist.hom.app (H.obj X))
    (hφ : ∀ X : C, H.map (pivotalIsoApp X).hom ≫
      (H.mapDoubleRightDualIso X).hom = (pivotalIsoApp (H.obj X)).hom)
    (g : S.Generator) :
    (I.ribbonEvaluation ⋙ H).map (DualitySignature.FreeRigid.coupon
      (S := S.toDualitySignature) g) ≫ (comparisonWord I H g.targetObject).hom =
        (comparisonWord I H g.sourceObject).hom ≫
          (transportedInterpretation I H).ribbonEvaluation.map
            (DualitySignature.FreeRigid.coupon (S := S.toDualitySignature) g) := by
  cases g with
  | coupon g =>
    rw [← S.coupon_def]
    exact couponGeneratorCompatibility I H g
  | cross positive p q =>
    rw [← S.cross_def]
    exact map_cross_comp_comparisonWord_hom I H positive p q
  | twist positive p =>
    rw [← S.twist_def]
    exact twistGeneratorCompatibility I H hθ positive p
  | pivotal positive c =>
    rw [← S.pivotal_def]
    cases positive with
    | false => exact pivotalGeneratorCompatibility_negative I H hφ c
    | true => exact pivotalGeneratorCompatibility_positive I H hφ c

/-- The single full natural-isomorphism construction uses the existing universal supplier.
Its only compatibility dependency is the preceding proved-in-place generator theorem. -/
def targetComparison (I : S.couponSignature.Interpretation C) (H : C ⥤ D) [H.Braided]
    (hθ : ∀ X : C, H.map (BalancedCategory.twist.hom.app X) =
      BalancedCategory.twist.hom.app (H.obj X))
    (hφ : ∀ X : C, H.map (pivotalIsoApp X).hom ≫
      (H.mapDoubleRightDualIso X).hom = (pivotalIsoApp (H.obj X)).hom) :
    I.ribbonEvaluation ⋙ H ≅ (transportedInterpretation I H).ribbonEvaluation :=
  DualitySignature.FreeRigid.monoidalNatIso
    (F := I.ribbonEvaluation ⋙ H)
    (G := (transportedInterpretation I H).ribbonEvaluation)
    (e := transportedColorComparison I H) (allGeneratorCompatibility I H hθ hφ)

instance targetComparison_isMonoidal
    (I : S.couponSignature.Interpretation C) (H : C ⥤ D) [H.Braided]
    (hθ : ∀ X : C, H.map (BalancedCategory.twist.hom.app X) =
      BalancedCategory.twist.hom.app (H.obj X))
    (hφ : ∀ X : C, H.map (pivotalIsoApp X).hom ≫
      (H.mapDoubleRightDualIso X).hom = (pivotalIsoApp (H.obj X)).hom) :
    NatTrans.IsMonoidal (targetComparison I H hθ hφ).hom := by
  dsimp only [targetComparison]
  exact DualitySignature.FreeRigid.isMonoidal_monoidalNatIso_hom _

/-- The construction compares every actual free-rigid source term, not only its generators. -/
theorem targetComparison_naturality
    (I : S.couponSignature.Interpretation C) (H : C ⥤ D) [H.Braided]
    (hθ : ∀ X : C, H.map (BalancedCategory.twist.hom.app X) =
      BalancedCategory.twist.hom.app (H.obj X))
    (hφ : ∀ X : C, H.map (pivotalIsoApp X).hom ≫
      (H.mapDoubleRightDualIso X).hom = (pivotalIsoApp (H.obj X)).hom)
    {X Y : S.toDualitySignature.FreeRigid} (f : X ⟶ Y) :
    (I.ribbonEvaluation ⋙ H).map f ≫ (targetComparison I H hθ hφ).hom.app Y =
      (targetComparison I H hθ hφ).hom.app X ≫
        (transportedInterpretation I H).ribbonEvaluation.map f := by
  exact (targetComparison I H hθ hφ).hom.naturality f

/-- The canonical component at each ordered word retains EvalJ's actual object-image cast. -/
theorem targetComparison_wordComponent
    (I : S.couponSignature.Interpretation C) (H : C ⥤ D) [H.Braided]
    (hθ : ∀ X : C, H.map (BalancedCategory.twist.hom.app X) =
      BalancedCategory.twist.hom.app (H.obj X))
    (hφ : ∀ X : C, H.map (pivotalIsoApp X).hom ≫
      (H.mapDoubleRightDualIso X).hom = (pivotalIsoApp (H.obj X)).hom)
    (a : List (RibbonPort S.Color)) :
    (targetComparison I H hθ hφ).app
      (⟨S.wordObject a⟩ : S.toDualitySignature.FreeRigid) =
        formalComparison I H (S.wordObject a) ≪≫
          (eqToIso (ribbonEvaluation_obj_transportedInterpretation I H (S.wordObject a))).symm := by
  let X : S.toDualitySignature.FreeRigid := ⟨S.wordObject a⟩
  have hα : (targetComparison I H hθ hφ).app X =
      comparisonWord I H X.as := by
    apply Iso.ext
    rw [Iso.app_hom]
    dsimp only [targetComparison, comparisonWord]
    exact DualitySignature.FreeRigid.monoidalNatIso_hom_app _ X
  exact hα.trans (comparisonWord_eq_formal I H (S.wordObject a))

/-- The actual generating-color component follows from the existing singleton word API.
Both chosen object equalities remain in the component. -/
theorem targetComparison_colorComponent (I : S.couponSignature.Interpretation C)
    (H : C ⥤ D) [H.Braided]
    (hθ : ∀ X : C, H.map (BalancedCategory.twist.hom.app X) =
      BalancedCategory.twist.hom.app (H.obj X))
    (hφ : ∀ X : C, H.map (pivotalIsoApp X).hom ≫
      (H.mapDoubleRightDualIso X).hom = (pivotalIsoApp (H.obj X)).hom)
    (c : S.Color) :
    (targetComparison I H hθ hφ).app
        (DualitySignature.FreeRigid.of (S := S.toDualitySignature) c) =
      colorComparison I H c ≪≫
        (eqToIso (transportedInterpretation_obj I H c)).symm ≪≫
          ((transportedInterpretation I H).evaluationColor c).symm := by
  dsimp only [DualitySignature.FreeRigid.of]
  let J := transportedInterpretation I H
  let e := ribbonEvaluation_obj_transportedInterpretation I H (RigidObject.of c)
  have hc : J.evaluationColor c ≪≫ eqToIso (transportedInterpretation_obj I H c) =
      eqToIso e := by
    rw [J.evaluationColor_def, eqToIso_trans]
    rfl
  have h := targetComparison_wordComponent I H hθ hφ [RibbonPort.forward c]
  have h' : (targetComparison I H hθ hφ).app
      (⟨RigidObject.of c⟩ : S.toDualitySignature.FreeRigid) =
      colorComparison I H c ≪≫ (eqToIso e).symm := by
    simpa only [RibbonSignature.wordObject_singleton, RibbonPort.object_forward,
      formalComparison_of, RigidObject.eval_of, DualitySignature.FreeRigid.of, e] using h
  rw [← hc] at h'
  exact h'

/-- Actual identity comparison on every formal object, via native monoidal uniqueness.
The color comparison retains the chosen interpretation objects. -/
theorem identityWordCoherence (I : S.couponSignature.Interpretation C)
    (X : RigidObject S.Color) :
    let hθ : ∀ Y : C, (𝟭 C).map (BalancedCategory.twist.hom.app Y) =
        BalancedCategory.twist.hom.app ((𝟭 C).obj Y) :=
      fun Y => by simp only [Functor.id_map, Functor.id_obj];
    let hφ : ∀ Y : C, (𝟭 C).map (pivotalIsoApp Y).hom ≫
        ((𝟭 C).mapDoubleRightDualIso Y).hom = (pivotalIsoApp ((𝟭 C).obj Y)).hom :=
      fun Y => by
        rw [Functor.mapDoubleRightDualIso_id]
        simp only [Functor.id_map, Functor.id_obj, Iso.refl_hom, Category.comp_id];
    let J := transportedInterpretation I (𝟭 C);
    let e := fun c : S.Color => J.evaluationColor c ≪≫
      eqToIso ((transportedInterpretation_obj I (𝟭 C) c).trans
        (Functor.id_obj (I.obj c))) ≪≫ (I.evaluationColor c).symm;
    let δ := DualitySignature.FreeRigid.wordIso J.ribbonEvaluation I.ribbonEvaluation e X;
    (targetComparison I (𝟭 C) hθ hφ).hom.app
        (⟨X⟩ : S.toDualitySignature.FreeRigid) ≫ δ.hom =
      𝟙 (I.ribbonEvaluation.obj (⟨X⟩ : S.toDualitySignature.FreeRigid)) := by
  dsimp only
  let hθ : ∀ Y : C, (𝟭 C).map (BalancedCategory.twist.hom.app Y) =
      BalancedCategory.twist.hom.app ((𝟭 C).obj Y) :=
    fun Y => by simp only [Functor.id_map, Functor.id_obj]
  let hφ : ∀ Y : C, (𝟭 C).map (pivotalIsoApp Y).hom ≫
      ((𝟭 C).mapDoubleRightDualIso Y).hom = (pivotalIsoApp ((𝟭 C).obj Y)).hom :=
    fun Y => by
      rw [Functor.mapDoubleRightDualIso_id]
      simp only [Functor.id_map, Functor.id_obj, Iso.refl_hom, Category.comp_id]
  let J := transportedInterpretation I (𝟭 C)
  let α := targetComparison I (𝟭 C) hθ hφ
  let γ : J.ribbonEvaluation ≅ I.ribbonEvaluation :=
    α.symm ≪≫ I.ribbonEvaluation.rightUnitor
  have : NatTrans.IsMonoidal γ.hom := by
    dsimp only [γ, α]
    simp only [Iso.trans_hom, Iso.symm_hom]
    infer_instance
  have he : (fun c : S.Color =>
      γ.app (DualitySignature.FreeRigid.of (S := S.toDualitySignature) c)) =
      (fun c : S.Color => J.evaluationColor c ≪≫
        eqToIso
          ((transportedInterpretation_obj I (𝟭 C) c).trans (Functor.id_obj (I.obj c))) ≪≫
            (I.evaluationColor c).symm) := by
    funext c
    apply Iso.ext
    have hi : colorComparison I (𝟭 C) c = I.evaluationColor c := by
      apply Iso.ext
      rw [colorComparison_hom, Functor.id_map]
    have hc := congrArg Iso.inv
      (targetComparison_colorComponent I (𝟭 C) hθ hφ c)
    rw [Iso.app_inv, hi] at hc
    simpa only [γ, α, J, Iso.trans_hom, Iso.symm_hom, Iso.app_hom,
      NatTrans.comp_app, Functor.rightUnitor_hom_app, Functor.comp_obj, Functor.id_obj,
      Category.comp_id,
      Iso.trans_inv, Iso.symm_inv, eqToIso.inv, eqToIso.hom,
      Category.assoc] using hc
  have hw := congrArg Iso.hom
    (DualitySignature.FreeRigid.wordIso_app (S := S.toDualitySignature) γ X)
  rw [he, Iso.app_hom] at hw
  rw [hw]
  change α.hom.app _ ≫ γ.hom.app _ = _
  simpa only [γ, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Functor.rightUnitor_hom_app, Functor.comp_obj, Functor.id_obj, Category.comp_id] using
    (α.hom_inv_id_app (⟨X⟩ : S.toDualitySignature.FreeRigid))

end

end TauCeti.RibbonSignature.TargetFunctoriality
