/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Diagram.Ribbon.Evaluation
public import TauCeti.CategoryTheory.Monoidal.Free.DualitySignature.Interpretation
public import TauCeti.CategoryTheory.Monoidal.Rigid.Functor

/-!
# Transporting ribbon interpretations along a strong braided functor

User coupons are transported through complete ordered-word comparisons. The resulting
interpretation uses the chosen structures of D. The canonical comparison respects the unit,
tensor product and both signed crossing generators. Full generator compatibility and a
monoidal comparison natural in every source term remain to be established.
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

/-- Actual colour image comparison, retaining EvalI's source-object equality. -/
def colourComparison (I : S.couponSignature.Interpretation C) (H : C ⥤ D)
    (c : S.Color) :
    (I.ribbonEvaluation ⋙ H).obj (DualitySignature.FreeRigid.of c) ≅ H.obj (I.obj c) :=
  eqToIso (congrArg H.obj
    ((congrArg I.ribbonEvaluation.obj (S.mk_wordObject_forward c)).symm.trans
      (I.ribbonEvaluation_obj_forward c)))

/-- Native strong-monoidal word comparison followed by the colour comparison extension.
Unit, tensor, left-dual and right-dual comparisons remain the native mapWordIso ones. -/
def formalComparison (I : S.couponSignature.Interpretation C) (H : C ⥤ D) [H.Monoidal]
    (X : RigidObject S.Color) :
    (I.ribbonEvaluation ⋙ H).obj (⟨X⟩ : S.toDualitySignature.FreeRigid) ≅
      RigidObject.eval (fun c : S.toDualitySignature.Obj => H.obj (I.obj c)) X :=
  DualitySignature.FreeRigid.mapWordIso (I.ribbonEvaluation ⋙ H) X ≪≫
    RigidObject.evalIso (colourComparison I H) X

/-- The complete ordered word comparison at the actual C interpretation of that word. -/
def interpretedWordComparison (I : S.couponSignature.Interpretation C)
    (H : C ⥤ D) [H.Monoidal] (a : List (RibbonPort S.Color)) :
    H.obj (RigidObject.eval (fun c : S.toDualitySignature.Obj => I.obj c) (S.wordObject a)) ≅
      RigidObject.eval (fun c : S.toDualitySignature.Obj => H.obj (I.obj c))
        (S.wordObject a) :=
  (H.mapIso (eqToIso (I.ribbonEvaluation_obj_wordObject a))).symm ≪≫
    formalComparison I H (S.wordObject a)

/-- J transports user coupons through H and the actual complete-word comparisons.
Its ribbonEvaluation will use D's chosen braiding, twist and pivotal structure. -/
def transportedInterpretation (I : S.couponSignature.Interpretation C)
    (H : C ⥤ D) [H.Monoidal] : S.couponSignature.Interpretation D where
  obj c := H.obj (I.obj c)
  coupon g := (interpretedWordComparison I H (S.source g)).inv ≫
    H.map (I.coupon g) ≫ (interpretedWordComparison I H (S.target g)).hom

/-- A public defining equation supplies the evaluated formal object without unfolding Eval. -/
private theorem evaluatedFormalObject (I : S.couponSignature.Interpretation C)
    (X : RigidObject S.Color) :
    I.ribbonEvaluation.obj (⟨X⟩ : S.toDualitySignature.FreeRigid) =
      RigidObject.eval (fun c : S.toDualitySignature.Obj => I.obj c) X := by
  rw [I.ribbonEvaluation_def]
  exact DualitySignature.FreeRigid.lift_obj _ _ _

/-- EvalJ's actual formal image is compared with the chosen H-images of I's colours. -/
theorem evaluatedTransportedFormalObject (I : S.couponSignature.Interpretation C)
    (H : C ⥤ D) [H.Monoidal] (X : RigidObject S.Color) :
    (transportedInterpretation I H).ribbonEvaluation.obj
        (⟨X⟩ : S.toDualitySignature.FreeRigid) =
      RigidObject.eval (fun c : S.toDualitySignature.Obj => H.obj (I.obj c)) X :=
  (evaluatedFormalObject (transportedInterpretation I H) X).trans
    (congrArg (fun f : S.toDualitySignature.Obj → D => RigidObject.eval f X)
      (funext (fun c => by dsimp only [transportedInterpretation])))

/-- The actual colour comparison into EvalJ, including EvalJ's image equality. -/
private def comparisonColour (I : S.couponSignature.Interpretation C) (H : C ⥤ D) [H.Monoidal]
    (c : S.Color) :
    (I.ribbonEvaluation ⋙ H).obj (DualitySignature.FreeRigid.of c) ≅
      (transportedInterpretation I H).ribbonEvaluation.obj (DualitySignature.FreeRigid.of c) :=
  colourComparison I H c ≪≫
    (eqToIso ((congrArg (transportedInterpretation I H).ribbonEvaluation.obj
      (S.mk_wordObject_forward c)).symm.trans
        ((transportedInterpretation I H).ribbonEvaluation_obj_forward c))).symm

/-- The native word comparison used in the single natural-isomorphism construction. -/
def comparisonWord (I : S.couponSignature.Interpretation C) (H : C ⥤ D) [H.Monoidal]
    (X : RigidObject S.Color) :=
  DualitySignature.FreeRigid.wordIso (I.ribbonEvaluation ⋙ H)
    (transportedInterpretation I H).ribbonEvaluation (comparisonColour I H) X

omit [BraidedCategory D] [BalancedCategory D] [PivotalCategory D] in
/-- The canonical comparison at the empty formal boundary retains K's unit comparison. -/
theorem formalComparison_unit_hom (I : S.couponSignature.Interpretation C)
    (H : C ⥤ D) [H.Monoidal] :
    (formalComparison I H (.unit : RigidObject S.Color)).hom =
      CategoryTheory.Functor.OplaxMonoidal.η (I.ribbonEvaluation ⋙ H) := by
  dsimp only [formalComparison]
  have he := congrArg Iso.hom
    (RigidObject.evalIso_unit (colourComparison I H))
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
    (RigidObject.evalIso_tensor (colourComparison I H) X Y)).trans (tensorIso_hom _ _)
  refine (Iso.trans_hom _ _).trans
    ((congrArg₂ (· ≫ ·)
      (DualitySignature.FreeRigid.mapWordIso_tensor_hom (I.ribbonEvaluation ⋙ H) X Y)
      he).trans ?_)
  have ht := tensorHom_comp_tensorHom
    (DualitySignature.FreeRigid.mapWordIso (I.ribbonEvaluation ⋙ H) X).hom
    (DualitySignature.FreeRigid.mapWordIso (I.ribbonEvaluation ⋙ H) Y).hom
    (RigidObject.evalIso (colourComparison I H) X).hom
    (RigidObject.evalIso (colourComparison I H) Y).hom
  have hh := congrArg₂ (· ⊗ₘ ·)
    (Iso.trans_hom
      (DualitySignature.FreeRigid.mapWordIso (I.ribbonEvaluation ⋙ H) X)
      (RigidObject.evalIso (colourComparison I H) X)).symm
    (Iso.trans_hom
      (DualitySignature.FreeRigid.mapWordIso (I.ribbonEvaluation ⋙ H) Y)
      (RigidObject.evalIso (colourComparison I H) Y)).symm
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (ht.trans hh))

/-- The exact evaluated-colour comparison for a single evaluator. -/
private def evaluationColour (I : S.couponSignature.Interpretation C) (c : S.Color) :
    I.ribbonEvaluation.obj (DualitySignature.FreeRigid.of c) ≅ I.obj c :=
  eqToIso ((congrArg I.ribbonEvaluation.obj (S.mk_wordObject_forward c)).symm.trans
    (I.ribbonEvaluation_obj_forward c))

omit [BraidedCategory C] [BalancedCategory C] [PivotalCategory C] in
/-- Extending colour equality casts retains the identity heterogeneous image.
Only equality proofs are identified; no monoidal data is identified by proof irrelevance. -/
private theorem evalIso_eqToIso_hom_heq_id (f g : S.Color → C)
    (h : ∀ c, f c = g c) (X : RigidObject S.Color) :
    (RigidObject.evalIso (fun c => eqToIso (h c)) X).hom ≍
      𝟙 (RigidObject.eval g X) := by
  have hfg : f = g := funext h
  subst g
  have he : (fun c => eqToIso (h c)) = (fun c => Iso.refl (f c)) := by
    funext c
    have hp : h c = rfl := Subsingleton.elim _ _
    rw [hp]
    rfl
  rw [he, RigidObject.evalIso_refl, Iso.refl_hom]

/-- Canonical bridge from the native word comparison to the actual evaluator object equality.
The public structural-data equation and native word comparison determine the cast. -/
private theorem evaluationWordComparison (I : S.couponSignature.Interpretation C)
    (X : RigidObject S.Color) :
    DualitySignature.FreeRigid.mapWordIso I.ribbonEvaluation X ≪≫
      RigidObject.evalIso (evaluationColour I) X =
        eqToIso (evaluatedFormalObject I X) := by
  let f : S.Color → C := fun c => I.ribbonEvaluation.obj (DualitySignature.FreeRigid.of c)
  let g : S.Color → C := fun c => I.obj c
  let h : ∀ c, f c = g c := fun c =>
    ((congrArg I.ribbonEvaluation.obj (S.mk_wordObject_forward c)).symm.trans
      (I.ribbonEvaluation_obj_forward c))
  have hword := DualitySignature.Interpretation.ribbonEvaluation_mapWordIso_hom_heq I X
  have heval : (RigidObject.evalIso (evaluationColour I) X).hom ≍
      𝟙 (RigidObject.eval g X) :=
    evalIso_eqToIso_hom_heq_id f g h X
  have hA := evaluatedFormalObject I X
  have hB : RigidObject.eval f X = RigidObject.eval g X :=
    congrArg (fun k : S.Color → C => RigidObject.eval k X) (funext h)
  have hcomp := heq_comp hA hB rfl hword heval
  have hcast : (DualitySignature.FreeRigid.mapWordIso I.ribbonEvaluation X).hom ≫
      (RigidObject.evalIso (evaluationColour I) X).hom = eqToHom hA :=
    eq_of_heq ((hcomp.trans (heq_of_eq (Category.id_comp _))).trans
      (eqToHom_heq_id_cod _ _ hA).symm)
  apply Iso.ext
  exact (Iso.trans_hom _ _).trans (hcast.trans (eqToIso.hom hA).symm)

/-- The native wordIso is exactly the complete canonical comparison with EvalJ's image cast. -/
theorem comparisonWord_eq_formal (I : S.couponSignature.Interpretation C)
    (H : C ⥤ D) [H.Monoidal] (X : RigidObject S.Color) :
    comparisonWord I H X = formalComparison I H X ≪≫
      (eqToIso (evaluatedTransportedFormalObject I H X)).symm := by
  let J := transportedInterpretation I H
  let K := I.ribbonEvaluation ⋙ H
  have he : comparisonColour I H = fun c =>
      colourComparison I H c ≪≫ (evaluationColour J c).symm := by
    rfl
  have hext : RigidObject.evalIso (comparisonColour I H) X =
      RigidObject.evalIso (colourComparison I H) X ≪≫
        (RigidObject.evalIso (evaluationColour J) X).symm :=
    (congrArg (fun e => RigidObject.evalIso e X) he).trans
      ((RigidObject.evalIso_trans _ _ X).trans
        (congrArg (RigidObject.evalIso (colourComparison I H) X ≪≫ ·)
          (RigidObject.evalIso_symm (evaluationColour J) X)))
  have hinv : (RigidObject.evalIso (evaluationColour J) X).symm ≪≫
      (DualitySignature.FreeRigid.mapWordIso J.ribbonEvaluation X).symm =
        (eqToIso (evaluatedFormalObject J X)).symm := by
    apply Iso.ext
    simpa only [Iso.trans_hom, Iso.symm_hom] using
      (Iso.trans_inv _ _).symm.trans
        (congrArg Iso.inv (evaluationWordComparison J X))
  have hcast : (eqToIso (evaluatedFormalObject J X)).symm =
      (eqToIso (evaluatedTransportedFormalObject I H X)).symm := rfl
  calc
    comparisonWord I H X =
        DualitySignature.FreeRigid.mapWordIso K X ≪≫
          RigidObject.evalIso (comparisonColour I H) X ≪≫
            (DualitySignature.FreeRigid.mapWordIso J.ribbonEvaluation X).symm :=
      by
        dsimp only [comparisonWord]
        exact DualitySignature.FreeRigid.wordIso_eq_mapWordIso
          (S := S.toDualitySignature) K J.ribbonEvaluation (comparisonColour I H) X
    _ = DualitySignature.FreeRigid.mapWordIso K X ≪≫
        (RigidObject.evalIso (colourComparison I H) X ≪≫
          (RigidObject.evalIso (evaluationColour J) X).symm) ≪≫
            (DualitySignature.FreeRigid.mapWordIso J.ribbonEvaluation X).symm :=
      congrArg (fun i => DualitySignature.FreeRigid.mapWordIso K X ≪≫ i ≪≫
        (DualitySignature.FreeRigid.mapWordIso J.ribbonEvaluation X).symm) hext
    _ = DualitySignature.FreeRigid.mapWordIso K X ≪≫
        RigidObject.evalIso (colourComparison I H) X ≪≫
          ((RigidObject.evalIso (evaluationColour J) X).symm ≪≫
            (DualitySignature.FreeRigid.mapWordIso J.ribbonEvaluation X).symm) := by
      exact congrArg (DualitySignature.FreeRigid.mapWordIso K X ≪≫ ·)
        (Iso.trans_assoc (RigidObject.evalIso (colourComparison I H) X)
          (RigidObject.evalIso (evaluationColour J) X).symm
          (DualitySignature.FreeRigid.mapWordIso J.ribbonEvaluation X).symm)
    _ = DualitySignature.FreeRigid.mapWordIso K X ≪≫
        RigidObject.evalIso (colourComparison I H) X ≪≫
          (eqToIso (evaluatedFormalObject J X)).symm :=
      congrArg (fun i => DualitySignature.FreeRigid.mapWordIso K X ≪≫
        RigidObject.evalIso (colourComparison I H) X ≪≫ i) hinv
    _ = formalComparison I H X ≪≫
        (eqToIso (evaluatedTransportedFormalObject I H X)).symm := by
      dsimp only [formalComparison]
      exact (Iso.trans_assoc (DualitySignature.FreeRigid.mapWordIso K X)
        (RigidObject.evalIso (colourComparison I H) X)
        (eqToIso (evaluatedFormalObject J X)).symm).symm.trans
          (congrArg (formalComparison I H X ≪≫ ·) hcast)

/-- The actual forward tensorator is the inverse of the already proved canonical cast.
This uses the chosen evaluator instance and native strong-monoidal cancellation. -/
private theorem evaluationForwardTensorator (I : S.couponSignature.Interpretation C)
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
private theorem wordComparison_crossingSquare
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

omit [RigidCategory C] [BalancedCategory C] [PivotalCategory C] in
/-- Equality transport of either chosen braiding direction, with both endpoints retained. -/
private theorem signedBraidingTransport {A A' B B' : C} (eA : A = A') (eB : B = B')
    (positive : Bool) :
    (if positive then (β_ A B).hom else (β_ B A).inv) =
      eqToHom (congrArg₂ (fun X Y : C => X ⊗ Y) eA eB) ≫
        (if positive then (β_ A' B').hom else (β_ B' A').inv) ≫
          eqToHom (congrArg₂ (fun X Y : C => X ⊗ Y) eB eA).symm := by
  cases eA
  cases eB
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- The public signed crossing image agrees with the actual chosen δ/μ data.
The complete two-port source and target remain the native tensor boundaries. -/
private theorem evaluationCrossing (I : S.couponSignature.Interpretation C)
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
  have hμ := evaluationForwardTensorator I Y X
  have hB : a = eqToHom eAB ≫ b ≫ eqToHom eBA.symm :=
    signedBraidingTransport eX eY positive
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
theorem crossGeneratorCompatibility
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
  have mappedBraiding (A B : C) :
      H.map (if positive then (β_ A B).hom else (β_ B A).inv) =
        CategoryTheory.Functor.OplaxMonoidal.δ H A B ≫
          (if positive then (β_ (H.obj A) (H.obj B)).hom
            else (β_ (H.obj B) (H.obj A)).inv) ≫
              CategoryTheory.Functor.LaxMonoidal.μ H B A := by
    cases positive with
    | false =>
      change H.map (β_ B A).inv =
        CategoryTheory.Functor.OplaxMonoidal.δ H A B ≫
          (β_ (H.obj B) (H.obj A)).inv ≫ CategoryTheory.Functor.LaxMonoidal.μ H B A
      apply (cancel_epi (H.map (β_ B A).hom)).1
      rw [← H.map_comp, Iso.hom_inv_id, H.map_id, CategoryTheory.Functor.map_braiding]
      simp only [Category.assoc, CategoryTheory.Functor.Monoidal.μ_δ_assoc,
        Iso.hom_inv_id_assoc, CategoryTheory.Functor.Monoidal.δ_μ]
    | true => exact CategoryTheory.Functor.map_braiding H A B
  -- The receiver F is generic here; H.map never rewrites through an opaque Eval carrier.
  have mappedStructural (F : S.toDualitySignature.FreeRigid ⥤ C) [F.Monoidal]
      (U V : S.toDualitySignature.FreeRigid) :
      H.map (CategoryTheory.Functor.OplaxMonoidal.δ F U V ≫
        (if positive then (β_ (F.obj U) (F.obj V)).hom else (β_ (F.obj V) (F.obj U)).inv) ≫
          CategoryTheory.Functor.LaxMonoidal.μ F V U) =
        CategoryTheory.Functor.OplaxMonoidal.δ (F ⋙ H) U V ≫
          (if positive then (β_ ((F ⋙ H).obj U) ((F ⋙ H).obj V)).hom
            else (β_ ((F ⋙ H).obj V) ((F ⋙ H).obj U)).inv) ≫
              CategoryTheory.Functor.LaxMonoidal.μ (F ⋙ H) V U := by
    let a := if positive then (β_ (F.obj U) (F.obj V)).hom
      else (β_ (F.obj V) (F.obj U)).inv
    let b := if positive then (β_ (H.obj (F.obj U)) (H.obj (F.obj V))).hom
      else (β_ (H.obj (F.obj V)) (H.obj (F.obj U))).inv
    have split : H.map (CategoryTheory.Functor.OplaxMonoidal.δ F U V ≫ a ≫
        CategoryTheory.Functor.LaxMonoidal.μ F V U) =
      H.map (CategoryTheory.Functor.OplaxMonoidal.δ F U V) ≫ H.map a ≫
        H.map (CategoryTheory.Functor.LaxMonoidal.μ F V U) :=
      (H.map_comp _ _).trans
        (congrArg (H.map (CategoryTheory.Functor.OplaxMonoidal.δ F U V) ≫ ·)
          (H.map_comp _ _))
    have hb := mappedBraiding (F.obj U) (F.obj V)
    have expand := congrArg
      (H.map (CategoryTheory.Functor.OplaxMonoidal.δ F U V) ≫ ·)
        (congrArg (· ≫ H.map (CategoryTheory.Functor.LaxMonoidal.μ F V U)) hb)
    have merge := congrArg₂ (· ≫ ·)
      (CategoryTheory.Functor.OplaxMonoidal.comp_δ F H U V)
      (congrArg (b ≫ ·) (CategoryTheory.Functor.LaxMonoidal.comp_μ F H V U))
    calc
      _ = H.map (CategoryTheory.Functor.OplaxMonoidal.δ F U V) ≫ H.map a ≫
          H.map (CategoryTheory.Functor.LaxMonoidal.μ F V U) := split
      _ = (H.map (CategoryTheory.Functor.OplaxMonoidal.δ F U V) ≫
          CategoryTheory.Functor.OplaxMonoidal.δ H (F.obj U) (F.obj V)) ≫ b ≫
            (CategoryTheory.Functor.LaxMonoidal.μ H (F.obj V) (F.obj U) ≫
              H.map (CategoryTheory.Functor.LaxMonoidal.μ F V U)) := by
        simpa only [Category.assoc] using expand
      _ = _ := by
        simpa only [Category.assoc, CategoryTheory.Functor.comp_obj] using merge.symm
  have image := (congrArg H.map (evaluationCrossing I positive p q)).trans
    (mappedStructural I.ribbonEvaluation X Y)
  have targetImage := evaluationCrossing J positive p q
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
        (comparisonColour I H) (X ⊗ Y).as).hom := by
    dsimp only [comparisonWord]
    rw [wXY]
  have comparisonYX : (comparisonWord I H (S.wordObject [q, p])).hom ≍
      (DualitySignature.FreeRigid.wordIso K J.ribbonEvaluation
        (comparisonColour I H) (Y ⊗ X).as).hom := by
    dsimp only [comparisonWord]
    rw [wYX]
  have left := heq_comp (congrArg K.obj tXY) (congrArg K.obj tYX)
    (congrArg J.ribbonEvaluation.obj tYX) (heq_of_eq image) comparisonYX
  have right := heq_comp (congrArg K.obj tXY) (congrArg J.ribbonEvaluation.obj tXY)
    (congrArg J.ribbonEvaluation.obj tYX) comparisonXY (heq_of_eq targetImage)
  have square := wordComparison_crossingSquare K J.ribbonEvaluation
    (comparisonColour I H) positive X Y
  exact eq_of_heq (left.trans ((heq_of_eq square).trans right.symm))

end

end TauCeti.RibbonSignature.TargetFunctoriality
