/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.SmoothGoodCover.CircleBundle.SignBockstein.Cech.Comparison

/-!
# The actual smooth sign cocycle of a marked double cover

The pointwise sign map sends the actual deck Čech class to the class of the same smooth
transition functions, retaining the native ordered transition convention.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology TopologicalSpace Opposite
open scoped ContDiff Manifold

namespace TauCeti.SignLine

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM)
  {M E : Type} [TopologicalSpace M] [ChartedSpace HM M] [TopologicalSpace E]
  [MulAction ℤˣ E] {q : E → M} (hq : IsQuotientCoveringMap q ℤˣ)
  (C : SmoothGoodCover IM (M := M)) (e : C.Index → E)
  (he : ∀ i, (C.openSet i : Set M) ⊆ (hq.isLocalHomeomorph.localInverseAt (e i)).source)

/-- The actual pointwise sign map on the Čech complexes of this good cover. -/
def smoothSignCechMap :
    (cechComplexFunctor C.openSet).obj
        ((_root_.TopCat.of M).locallyConstantAddCommGrpSheaf (ULift.{0} (ZMod 2))).obj ⟶
      (cechComplexFunctor C.openSet).obj
        ((smoothSheafCommGroup IM (𝓡 1) M Circle).obj ⋙ commGroupAddCommGroupEquivalence.functor) :=
  (cechComplexFunctor C.openSet).map (locallyConstantToSmoothSign IM M).hom

/-- The same deck Čech class maps to the class of the actual smooth sign transitions. -/
theorem homologyMap_smoothSignCechMap_deckCechClass :
    HomologicalComplex.homologyMap (smoothSignCechMap IM C) 1 (deckCechClass hq C.openSet e he) =
      NonabelianCechH1.smoothCechHomologyEquiv C.openSet
        (NonabelianCechH1.mk (fun i j ↦ signTransition hq (e i) (e j))
          (signTransition_smoothGoodCoverCocycle hq IM C e he)) := by
  let K := (cechComplexFunctor C.openSet).obj
    ((_root_.TopCat.of M).locallyConstantAddCommGrpSheaf (ULift.{0} (ZMod 2))).obj
  let L := (cechComplexFunctor C.openSet).obj
    ((smoothSheafCommGroup IM (𝓡 1) M Circle).obj ⋙ commGroupAddCommGroupEquivalence.functor)
  let φ : K ⟶ L := smoothSignCechMap IM C
  let d := cycle K (deckCechOne hq C.openSet e he) (deckCechOne_d hq C.openSet e he)
  let z := HomologicalComplex.cyclesMap φ 1 d
  have hi : L.iCycles 1 z = φ.f 1 (deckCechOne hq C.openSet e he) := by
    have h := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i φ 1) d
    change L.iCycles 1 z = φ.f 1 (K.iCycles 1 d) at h
    exact h.trans (congrArg (φ.f 1) (i_cycle K _ _))
  have hz (a : Fin 2 → C.Index) :
      Pi.π (fun a : Fin 2 → C.Index ↦ (smoothSheafCircle IM M).obj.obj
        (op (∏ᶜ fun j ↦ C.openSet (a j)))) a (L.iCycles 1 z) =
      (contMDiffAdditivePresheaf.forget₂Iso IM (𝓡 1) M Circle).hom.app _
        ((contMDiffAdditivePresheaf IM (𝓡 1) ∞ M Circle).map
          (homOfLE (le_inf (leOfHom (Pi.π (fun j : Fin 2 ↦ C.openSet (a j)) 0))
            (leOfHom (Pi.π (fun j : Fin 2 ↦ C.openSet (a j)) 1)))).op
          ((signTransition_smoothGoodCoverCocycle hq IM C e he).cechCocycle.val
            (a 0) (a 1))) := by
    rw [hi]
    have hπ := ConcreteCategory.congr_hom
      (TauCeti.CategoryTheory.cechComplexFunctor_map_f_π C.openSet
        ((_root_.TopCat.of M).locallyConstantAddCommGrpSheaf (ULift.{0} (ZMod 2))).obj
        (locallyConstantToSmoothSign IM M).hom 1 a) (deckCechOne hq C.openSet e he)
    erw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hπ
    erw [hπ]
    have hd : Pi.π (fun a : Fin 2 → C.Index ↦
        ((_root_.TopCat.of M).locallyConstantAddCommGrpSheaf (ULift.{0} (ZMod 2))).obj.obj
          (op (∏ᶜ fun j ↦ C.openSet (a j)))) a (deckCechOne hq C.openSet e he) =
        deckCechComponent hq C.openSet e he a := by
      have h := deckCechOne_component hq C.openSet e he a
      rw [TopCat.cechLocallyConstantComponent_apply] at h
      erw [TauCeti.CategoryTheory.cechXIso_hom_π_apply] at h
      exact h
    erw [hd]
    apply Additive.toMul.injective
    apply ContMDiffMap.ext
    intro x
    erw [contMDiffAdditivePresheaf.toMul_forget₂Iso_hom_app_apply,
      contMDiffAdditivePresheaf.eval_map, IsContMDiffGroupCocycle.eval_cechCocycle]
    rfl
  have hs := NonabelianCechH1.smoothCechHomologyEquiv_mk
    (signTransition_smoothGoodCoverCocycle hq IM C e he) z hz
  rw [hs]
  simpa only [deckCechClass, K, L, d, z, φ, ConcreteCategory.comp_apply] using
    ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality φ 1) d

section SignCoefficientDiagram

variable (M : Type) [TopologicalSpace M] [ChartedSpace HM M]

-- Normalize the nested native sheafification and short-complex coefficient carriers.
/-- The sign component of the actual coefficient diagram acts on locally constant sections. -/
theorem constantModTwoToSmoothCircleExponential_τ₃ :
    (constantModTwoToSmoothCircleExponential IM M).τ₃ =
      ((_root_.TopCat.of M).constantSheafIsoLocallyConstant (ULift.{0} (ZMod 2))).hom ≫
        locallyConstantToSmoothSign IM M := by
  change (constantSheaf (Opens.grothendieckTopology (_root_.TopCat.of M)) AddCommGrpCat.{0}).map
      (AddCommGrpCat.ofHom ((ZMod.toAddCircle : ZMod 2 →+ UnitAddCircle).comp
          (AddEquiv.ulift : ULift.{0} (ZMod 2) ≃+ ZMod 2).toAddMonoidHom)) ≫
      smoothSheafAddCommGroup.ofConstantSheaf IM 𝓘(ℝ) M UnitAddCircle ≫
      (smoothSheafAddCommGroup.addCircleIsoCircle IM M 1).hom = _
  apply constantSheaf_hom_ext
  change toSheafify (Opens.grothendieckTopology (_root_.TopCat.of M))
      ((Functor.const _).obj (AddCommGrpCat.of (ULift.{0} (ZMod 2)))) ≫
      (((constantSheaf (Opens.grothendieckTopology (_root_.TopCat.of M)) AddCommGrpCat.{0}).map
        (AddCommGrpCat.ofHom ((ZMod.toAddCircle : ZMod 2 →+ UnitAddCircle).comp
          (AddEquiv.ulift : ULift.{0} (ZMod 2) ≃+ ZMod 2).toAddMonoidHom))).hom ≫
        (smoothSheafAddCommGroup.ofConstantSheaf IM 𝓘(ℝ) M UnitAddCircle).hom ≫
        (smoothSheafAddCommGroup.addCircleIsoCircle IM M 1).hom.hom) =
    toSheafify (Opens.grothendieckTopology (_root_.TopCat.of M))
      ((Functor.const _).obj (AddCommGrpCat.of (ULift.{0} (ZMod 2)))) ≫
      (((_root_.TopCat.of M).constantSheafIsoLocallyConstant (ULift.{0} (ZMod 2))).hom.hom ≫
        (locallyConstantToSmoothSign IM M).hom)
  rw [toSheafify_comp_constantSheaf_map_hom_assoc,
    smoothSheafAddCommGroup.toSheafify_comp_ofConstantSheaf_hom_assoc,
    _root_.TopCat.toSheafify_comp_constantSheafIsoLocallyConstant_hom_hom_assoc]
  ext U a
  apply Additive.toMul.injective
  apply ContMDiffMap.ext
  intro x
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
  erw [smoothSheafAddCommGroup.addCircleIsoCircle_hom_app_apply,
    smoothSheafAddCommGroup.constToSmooth_app_apply]
  rw [_root_.TopCat.constToLocallyConstant_app_apply]
  rfl

-- Normalize the nested native sheafification and short-complex coefficient carriers.
/-- The integral component of the same diagram is the actual coefficient identification. -/
theorem constantModTwoToSmoothCircleExponential_τ₁ :
    (constantModTwoToSmoothCircleExponential IM M).τ₁ =
      ((_root_.TopCat.of M).constantSheafIsoLocallyConstant (ULift.{0} ℤ)).hom ≫
        TopCat.locallyConstantCoefficientSheafMap (_root_.TopCat.of M)
          (AddEquiv.ulift : ULift.{0} ℤ ≃+ ℤ).toAddMonoidHom := by
  change (constantSheaf (Opens.grothendieckTopology (_root_.TopCat.of M)) AddCommGrpCat.{0}).map
      (AddCommGrpCat.ofHom (AddEquiv.ulift : ULift.{0} ℤ ≃+ ℤ).toAddMonoidHom) ≫
      ((_root_.TopCat.of M).constantSheafIsoLocallyConstant ℤ).hom = _
  exact TopCat.constantSheafIsoLocallyConstant_coefficient_naturality (_root_.TopCat.of M)
    (AddEquiv.ulift : ULift.{0} ℤ ≃+ ℤ).toAddMonoidHom

/-- The actual locally constant coefficient row maps to the smooth circle exponential row. -/
def locallyConstantModTwoToSmoothCircle :
    TopCat.locallyConstantModTwoSequence (_root_.TopCat.of M) ⟶
      smoothSheafAddCommGroup.circleExponentialShortComplex IM M 1 :=
  (TopCat.constantModTwoIsoLocallyConstant (_root_.TopCat.of M)).inv ≫
    constantModTwoToSmoothCircleExponential IM M

/-- The third component is the actual smooth sign on sections. -/
theorem locallyConstantModTwoToSmoothCircle_τ₃ :
    (locallyConstantModTwoToSmoothCircle IM M).τ₃ = locallyConstantToSmoothSign IM M := by
  change ((_root_.TopCat.of M).constantSheafIsoLocallyConstant (ULift.{0} (ZMod 2))).inv ≫
    (constantModTwoToSmoothCircleExponential IM M).τ₃ = _
  erw [constantModTwoToSmoothCircleExponential_τ₃, Iso.inv_hom_id_assoc]

/-- The first component is the actual integral coefficient identification. -/
theorem locallyConstantModTwoToSmoothCircle_τ₁ :
    (locallyConstantModTwoToSmoothCircle IM M).τ₁ =
      TopCat.locallyConstantCoefficientSheafMap (_root_.TopCat.of M)
        (AddEquiv.ulift : ULift.{0} ℤ ≃+ ℤ).toAddMonoidHom := by
  change ((_root_.TopCat.of M).constantSheafIsoLocallyConstant (ULift.{0} ℤ)).inv ≫
    (constantModTwoToSmoothCircleExponential IM M).τ₁ = _
  erw [constantModTwoToSmoothCircleExponential_τ₁, Iso.inv_hom_id_assoc]

variable (C : SmoothGoodCover IM (M := M))

/-- The actual map of Čech short complexes induced by the locally constant coefficient diagram. -/
def locallyConstantModTwoCechToSmoothCircle :=
  (cechComplexFunctor C.openSet).mapShortComplex.map
    ((sheafToPresheaf _ _).mapShortComplex.map (locallyConstantModTwoToSmoothCircle IM M))

/-- The connecting map on the smooth sign image is the integral locally constant connecting map. -/
theorem δ_locallyConstantModTwoCechToSmoothCircle (n : ℕ) :
    HomologicalComplex.homologyMap (smoothSignCechMap IM C) n ≫
        (C.shortExact_cechComplex_circleExponentialShortComplex 1).δ n (n + 1) rfl =
      (TopCat.shortExact_cechComplex_locallyConstantModTwoSequence IM C).δ n (n + 1) rfl ≫
        HomologicalComplex.homologyMap
          ((cechComplexFunctor C.openSet).map
            (TopCat.locallyConstantCoefficientSheafMap (_root_.TopCat.of M)
              (AddEquiv.ulift : ULift.{0} ℤ ≃+ ℤ).toAddMonoidHom).hom) (n + 1) := by
  have h := (HomologicalComplex.HomologySequence.δ_naturality
    (locallyConstantModTwoCechToSmoothCircle IM M C)
    (TopCat.shortExact_cechComplex_locallyConstantModTwoSequence IM C)
    (C.shortExact_cechComplex_circleExponentialShortComplex 1) n (n + 1) rfl).symm
  change HomologicalComplex.homologyMap
      ((cechComplexFunctor C.openSet).map (locallyConstantModTwoToSmoothCircle IM M).τ₃.hom)
      n ≫ _ = _ ≫ HomologicalComplex.homologyMap
        ((cechComplexFunctor C.openSet).map (locallyConstantModTwoToSmoothCircle IM M).τ₁.hom)
        (n + 1) at h
  rw [locallyConstantModTwoToSmoothCircle_τ₃, locallyConstantModTwoToSmoothCircle_τ₁] at h
  exact h

end SignCoefficientDiagram

/-- The actual smooth sign transition class is the integral connecting image
of the same deck class. -/
theorem transitionClass_sign_eq_deckDelta :
    C.transitionClass
        (NonabelianCechH1.mk (fun i j ↦ signTransition hq (e i) (e j))
          (signTransition_smoothGoodCoverCocycle hq IM C e he)) =
      HomologicalComplex.homologyMap
        ((cechComplexFunctor C.openSet).map
          (TopCat.locallyConstantCoefficientSheafMap (_root_.TopCat.of M)
            (AddEquiv.ulift : ULift.{0} ℤ ≃+ ℤ).toAddMonoidHom).hom) 2
        ((TopCat.shortExact_cechComplex_locallyConstantModTwoSequence IM C).δ 1 2 rfl
          (deckCechClass hq C.openSet e he)) := by
  rw [SmoothGoodCover.transitionClass_def]
  have h := ConcreteCategory.congr_hom (δ_locallyConstantModTwoCechToSmoothCircle IM M C 1)
    (deckCechClass hq C.openSet e he)
  erw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h
  erw [homologyMap_smoothSignCechMap_deckCechClass IM hq C e he] at h
  exact h

end TauCeti.SignLine
