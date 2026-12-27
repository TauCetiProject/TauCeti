/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.SmoothGoodCover.CircleBundle.SignBockstein.CechSingularCoefficients
public import TauCeti.Topology.VectorBundle.Orientation.Complex.FiberwiseEquiv

/-!
# The integral singular transition class of the actual sign bundle

The actual marked deck class maps to the smooth sign transition class. Transport the
integral connecting image through the full native comparison, including its coefficient map.
-/

public noncomputable section

open Bundle CategoryTheory AlgebraicTopology TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti.SignLine

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM)
  {M E : Type} [TopologicalSpace M] [ChartedSpace HM M] [TopologicalSpace E]
  [MulAction ℤˣ E] {q : E → M} (hq : IsQuotientCoveringMap q ℤˣ)
  (C : SmoothGoodCover IM (M := M)) (e : C.Index → E)
  (he : ∀ i, (C.openSet i : Set M) ⊆ (hq.isLocalHomeomorph.localInverseAt (e i)).source)

/-- The singular class of the actual sign transitions is the integral coefficient reading
of the native mod-two Bockstein of the same marked deck class. -/
theorem singularTransitionClass_sign_eq_bockstein :
    (C.cechHomologyLocallyConstantIsoSingularCohomology ℤ 2).hom
        (C.transitionClass
          (NonabelianCechH1.mk (fun i j ↦ signTransition hq (e i) (e j))
            (signTransition_smoothGoodCoverCocycle hq IM C e he))) =
      (_root_.TopCat.of M).singularCohomologyValueMap (R := ModuleCat.of ℤ ℤ) ℤ
        integralCoeffIso.hom 2
        ((_root_.TopCat.of M).singularCohomologyBockstein (ModuleCat.of ℤ ℤ) ℤ
          (zmodCoefficientSequence_shortExact 2) 1 2 rfl
          ((C.cechHomologyLocallyConstantIsoSingularCohomology (ULift.{0} (ZMod 2)) 1).hom
            (deckCechClass hq C.openSet e he))) := by
  rw [transitionClass_sign_eq_deckDelta IM hq C e he]
  have hc := ConcreteCategory.congr_hom
    (TopCat.cechSingularComparison_coefficient_naturality IM C
      (AddEquiv.ulift : ULift.{0} ℤ ≃+ ℤ).toAddMonoidHom 2)
    ((TopCat.shortExact_cechComplex_locallyConstantModTwoSequence IM C).δ 1 2 rfl
      (deckCechClass hq C.openSet e he))
  have hb := ConcreteCategory.congr_hom
    (TopCat.δ_cechModTwo_comp_singularComparison IM C 1) (deckCechClass hq C.openSet e he)
  simp only [ConcreteCategory.comp_apply] at hc hb
  have hf : ModuleCat.ofHom
      (AddEquiv.ulift : ULift.{0} ℤ ≃+ ℤ).toAddMonoidHom.toIntLinearMap =
      integralCoeffIso.hom := by
    ext z
    exact (integralCoeffIso_hom_apply z).symm
  rw [hf] at hc
  exact hc.trans (congrArg
    ((_root_.TopCat.of M).singularCohomologyValueMap (R := ModuleCat.of ℤ ℤ) ℤ
      integralCoeffIso.hom 2) hb)

/-- The actual sign core is a smooth principal circle bundle in the native atlas. -/
instance contMDiffFiberBundle_principalSignCore :
    ContMDiffFiberBundle ∞ Circle (principalSignCore hq).Fiber IM (𝓡 1) := by
  unfold principalSignCore
  exact contMDiffFiberBundle_fiberBundleCoreOfGroupCocycle ∞ IM (𝓡 1) Circle _
    (signTransition hq) (fun _ _ _ _ hx ↦ signTransition_comp hq _ _ _ hx)
    (fun a ↦ (hq.isLocalHomeomorph.localInverseAt a).open_source)
    (Function.surjInv hq.surjective)
    (hq.isLocalHomeomorph.mem_localInverseAt_surjInv_source hq.surjective)
    (fun a b ↦ (hq.continuousOn_comp_deckChange signCircle a b).congr (fun _ _ ↦ rfl))
    (contMDiffOn_signTransition hq IM)

variable [FiniteDimensional ℝ EM] [IsManifold IM ∞ M] [T2Space M]
  [SecondCountableTopology M] [IM.Boundaryless]

/-- The native transition class of the actual principal sign core is computed by the same
marked sign cocycle, without changing the cover or the transition convention. -/
theorem circleBundleTransitionClass_principalSignCore :
    circleBundleTransitionClass (principalSignCore hq).Fiber IM =
      (C.cechHomologyLocallyConstantIsoSingularCohomology ℤ 2).hom
        (C.transitionClass
          (NonabelianCechH1.mk (fun i j ↦ signTransition hq (e i) (e j))
            (signTransition_smoothGoodCoverCocycle hq IM C e he))) := by
  let Z := principalSignCore hq
  have (i : C.Index) : MemTrivializationAtlas (Z.localTriv (e i)) := ⟨⟨e i, rfl⟩⟩
  have hchart (i : C.Index) : (C.openSet i : Set M) ⊆ (Z.localTriv (e i)).baseSet := by
    rw [← FiberBundleCore.baseSet_at]
    change (C.openSet i : Set M) ⊆ (principalSignCore hq).baseSet (e i)
    rw [principalSignCore_baseSet]
    exact he i
  rw [circleBundleTransitionClass_eq C (fun i ↦ Z.localTriv (e i)) hchart]
  refine congrArg (fun x ↦ (C.cechHomologyLocallyConstantIsoSingularCohomology ℤ 2).hom
    (C.transitionClass x))
    (NonabelianCechH1.mk_eq_mk_iff.2 (IsContMDiffCohomologous.of_eqOn fun i j x hx ↦ ?_))
  rw [FiberBundleCore.localTriv_coordChange Z (show x ∈ Z.baseSet (e i) ∩ Z.baseSet (e j)
    from by simpa only [Z, principalSignCore_baseSet, Set.mem_inter_iff]
      using And.intro (he i hx.1) (he j hx.2)), principalSignCore_coordChange, smul_eq_mul, mul_one]

/-- The native principal sign bundle has exactly the integral Bockstein transition class. -/
theorem circleBundleTransitionClass_principalSignCore_eq_bockstein :
    circleBundleTransitionClass (principalSignCore hq).Fiber IM =
      (_root_.TopCat.of M).singularCohomologyValueMap (R := ModuleCat.of ℤ ℤ) ℤ
        integralCoeffIso.hom 2
        ((_root_.TopCat.of M).singularCohomologyBockstein (ModuleCat.of ℤ ℤ) ℤ
          (zmodCoefficientSequence_shortExact 2) 1 2 rfl
          ((C.cechHomologyLocallyConstantIsoSingularCohomology (ULift.{0} (ZMod 2)) 1).hom
            (deckCechClass hq C.openSet e he))) :=
  (circleBundleTransitionClass_principalSignCore IM hq C e he).trans
    (singularTransitionClass_sign_eq_bockstein IM hq C e he)

/-- The actual native mod-two singular Bockstein image is killed by two, with the same
linear structure as the good-cover comparison and the native first Chern class. -/
theorem two_smul_singularBockstein_default (X : _root_.TopCat.{0})
    (R : ModuleCat.{0} ℤ) [Projective R] (n : ℕ)
    (a : X.singularCohomology R ℤ (ModuleCat.of ℤ (ULift.{0} (ZMod 2))) n) :
    (2 : ℤ) • X.singularCohomologyBockstein R ℤ
      (zmodCoefficientSequence_shortExact 2) n (n + 1) rfl a = 0 := by
  have h := X.singularCohomologyBockstein_comp R ℤ
    (zmodCoefficientSequence_shortExact 2) n (n + 1) rfl
  have hf : (zmodCoefficientSequence 2).f =
      𝟙 (ModuleCat.of ℤ (ULift.{0} ℤ)) + 𝟙 (ModuleCat.of ℤ (ULift.{0} ℤ)) := by
    rw [zmodCoefficientSequence_f]
    ext z
    simp [two_smul]
  rw [hf, _root_.ChainComplex.linearYonedaObjMap_add,
    _root_.ChainComplex.linearYonedaObjMap_id, HomologicalComplex.homologyMap_add,
    HomologicalComplex.homologyMap_id] at h
  have h' := ConcreteCategory.congr_hom h a
  simp only [ConcreteCategory.comp_apply, ModuleCat.hom_add, ModuleCat.hom_id,
    LinearMap.add_apply, LinearMap.id_apply, ModuleCat.hom_zero, LinearMap.zero_apply] at h'
  simpa only [two_zsmul] using h'


variable [CompactSpace M]

/-- The first Chern class of the line of the actual sign core is the native integral
Bockstein, changing both the singular-chain source and the cochain values to `ULift ℤ`.
The universal transition sign is removed using two-torsion rather than choosing a convention. -/
theorem lineFirstChernClass_principalSignCore_eq_bockstein :
    lineFirstChernClass ℂ (AssociatedBundle Circle (principalSignCore hq).Fiber ℂ)
        (Module.finrank_self ℂ) =
      (_root_.TopCat.of M).singularCohomologyBockstein (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
        (zmodCoefficientSequence_shortExact 2) 1 2 rfl
        ((_root_.TopCat.of M).singularCohomologyChainCoefficientMap ℤ
          (ModuleCat.of ℤ (ULift.{0} (ZMod 2))) integralCoeffIso.hom 1
          ((C.cechHomologyLocallyConstantIsoSingularCohomology (ULift.{0} (ZMod 2)) 1).hom
            (deckCechClass hq C.openSet e he))) := by
  let X := _root_.TopCat.of M
  let a := (C.cechHomologyLocallyConstantIsoSingularCohomology (ULift.{0} (ZMod 2)) 1).hom
    (deckCechClass hq C.openSet e he)
  let b := X.singularCohomologyChainCoefficientMap ℤ
    (ModuleCat.of ℤ (ULift.{0} (ZMod 2))) integralCoeffIso.hom 1 a
  let β := X.singularCohomologyBockstein (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
    (zmodCoefficientSequence_shortExact 2) 1 2 rfl b
  have hβ : (X.uliftIntCohomologyIso 2).inv
      (circleBundleTransitionClass (principalSignCore hq).Fiber IM) = β := by
    rw [circleBundleTransitionClass_principalSignCore_eq_bockstein IM hq C e he]
    exact TopCat.integralBockstein_ulift_reading X 1 a
  have ht := (uliftIntCohomologyIso_inv_circleBundleTransitionClass
    (principalSignCore hq).Fiber IM).symm.trans hβ
  have h2 : (2 : ℤ) • β = 0 := two_smul_singularBockstein_default X _ 1 b
  calc
    _ = ((circleBundleTransitionSign⁻¹ : ℤˣ) : ℤ) •
        ((circleBundleTransitionSign : ℤ) •
          lineFirstChernClass ℂ (AssociatedBundle Circle (principalSignCore hq).Fiber ℂ)
            (Module.finrank_self ℂ)) := by simp [smul_smul, ← Units.val_mul]
    _ = ((circleBundleTransitionSign⁻¹ : ℤˣ) : ℤ) • β := congrArg _ ht
    _ = β := unit_zsmul_eq_of_two_zsmul_eq_zero β h2 circleBundleTransitionSign⁻¹

omit [T2Space M] [SecondCountableTopology M] [CompactSpace M] in
/-- The same-base complex-linear sign-line isomorphism preserves the native complex Euler
class, hence the first Chern class with its real orientation `(v, i v)`. -/
theorem lineFirstChernClass_signCharacter_eq_principalSignCore :
    lineFirstChernClass ℂ (hq.characterCore signCharacter).Fiber (Module.finrank_self ℂ) =
      lineFirstChernClass ℂ (AssociatedBundle Circle (principalSignCore hq).Fiber ℂ)
        (Module.finrank_self ℂ) := by
  rw [lineFirstChernClass_def, lineFirstChernClass_def]
  exact (complexEulerClass_eq_of_fiberwise (Module.finrank_self ℂ) (Module.finrank_self ℂ)
    (φ := signLineFiberEquiv hq)
    ((signLineTotalHomeomorph hq).continuous.congr
      (fun v ↦ signLineTotalHomeomorph_fiber hq v.proj v.snd))).symm

/-- The first Chern class of the native sign-character line of this actual marked cover
is the integral Bockstein of its deck class through the native good-cover comparison. -/
theorem lineFirstChernClass_signCharacter_eq_bockstein :
    lineFirstChernClass ℂ (hq.characterCore signCharacter).Fiber (Module.finrank_self ℂ) =
      (_root_.TopCat.of M).singularCohomologyBockstein (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
        (zmodCoefficientSequence_shortExact 2) 1 2 rfl
        ((_root_.TopCat.of M).singularCohomologyChainCoefficientMap ℤ
          (ModuleCat.of ℤ (ULift.{0} (ZMod 2))) integralCoeffIso.hom 1
          ((C.cechHomologyLocallyConstantIsoSingularCohomology (ULift.{0} (ZMod 2)) 1).hom
            (deckCechClass hq C.openSet e he))) :=
  (lineFirstChernClass_signCharacter_eq_principalSignCore hq).trans
    (lineFirstChernClass_principalSignCore_eq_bockstein IM hq C e he)

omit [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [FiniteDimensional ℝ EM] [IsManifold IM ∞ M] [IM.Boundaryless] in
/-- The class used in the Chern-class calculation is exactly the existing marked singular
class, whose lift and good-cover independence were proved on this same cover. -/
theorem goodCoverDeckClass_eq_comparison :
    goodCoverDeckClass IM hq C e he =
      (C.cechHomologyLocallyConstantIsoSingularCohomology (ULift.{0} (ZMod 2)) 1).hom
        (deckCechClass hq C.openSet e he) := by
  rw [goodCoverDeckClass, deckSingularClass,
    C.cechHomologyLocallyConstantIsoSingularCohomology_def]

/-- The native sign-character first Chern class is the Bockstein of the existing marked
singular deck class, changing its singular-chain source along the actual integral isomorphism. -/
theorem lineFirstChernClass_signCharacter_eq_bockstein_goodCoverDeckClass :
    lineFirstChernClass ℂ (hq.characterCore signCharacter).Fiber (Module.finrank_self ℂ) =
      (_root_.TopCat.of M).singularCohomologyBockstein (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
        (zmodCoefficientSequence_shortExact 2) 1 2 rfl
        ((_root_.TopCat.of M).singularCohomologyChainCoefficientMap ℤ
          (ModuleCat.of ℤ (ULift.{0} (ZMod 2))) integralCoeffIso.hom 1
          (goodCoverDeckClass IM hq C e he)) := by
  rw [goodCoverDeckClass_eq_comparison IM hq C e he]
  exact lineFirstChernClass_signCharacter_eq_bockstein IM hq C e he

end TauCeti.SignLine
