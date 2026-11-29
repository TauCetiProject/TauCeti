/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Morphisms.AnalyticLocus
public import TauCeti.AlgebraicGeometry.AdicSpace.Morphisms.Finite.Presentation.Cancel

import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Affinoid.Complete.Chart
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Emptiness
import TauCeti.RingTheory.Huber.NoetherianType.TopologicallyFiniteType

/-!
# Analytic, noetherian, and discrete affinoid comparisons for `LocallyOfFinitePresentation`

This file compares `TauCeti.AdicSpace.LocallyOfFinitePresentation` with
`TauCeti.AdicSpace.LocallyOfFiniteType` and gives affinoid criteria:

* **Discrete-noetherian and analytic equivalence**: over `Y.IsLocallyHuberStandard`, the two
  properties coincide when every discrete complete affinoid open of `Y` is noetherian, and in
  particular whenever `Y` is analytic.
* **Affinoid criteria**: for `φ` topologically of finite type, `comapOfPresentation` and
  `comapOfPair` are locally of finite presentation under `IsHuberStandard A` and
  `DiscreteTopology A → φ.toRingHom.FinitePresentation` (automatically satisfied over strongly
  noetherian Tate bases).
* **Discrete affinoid comparison**: for discrete rings with `Pair.discrete`,
  `LocallyOfFinitePresentation (comapOfPair hS hT φ) ↔ φ.toRingHom.FinitePresentation`.

## Main results

* `locallyOfFinitePresentation_iff_locallyOfFiniteType_of_forall_discrete_isNoetherianRing`,
  `locallyOfFinitePresentation_iff_locallyOfFiniteType_of_analyticPoints_eq_univ`,
  `locallyOfFinitePresentation_iff_locallyOfFiniteType_of_isAnalytic`, and `IsLocallyNoetherian`
  counterparts.
* `LocallyOfFiniteType.locallyOfFinitePresentation_analyticLocusMap`.
* `locallyOfFinitePresentation_comapOfPresentation`, `locallyOfFinitePresentation_comapOfPair`,
  `locallyOfFinitePresentation_comapOfPair_of_isTateRing`.
* `LocallyOfFinitePresentation.finitePresentation_of_discreteTopology`,
  `locallyOfFinitePresentation_comapOfPair_discrete_iff`.

## References

* R. Huber, *Étale cohomology of rigid analytic varieties and adic spaces*, Aspects of
  Mathematics E30 (1996), §1.1–1.2.
* [T. Wedhorn, *Adic Spaces*][wedhorn_adic] (arXiv:1910.05934v1), Remark 6.37 and Definition 8.48.
-/

public section

open CategoryTheory TopologicalSpace Topology

namespace TauCeti.AdicSpace

open Huber PreAdicSpace ValuationSpectrum CompleteAffinoidOpen

universe u

variable {X Y : AdicSpace.{u}}

/-- **Discrete-noetherian criterion comparing `LocallyOfFinitePresentation` and
`LocallyOfFiniteType`**: over `Y.IsLocallyHuberStandard`, `f` is locally of finite presentation
iff it is locally of finite type whenever every discrete complete affinoid open of `Y` is
noetherian. -/
theorem locallyOfFinitePresentation_iff_locallyOfFiniteType_of_forall_discrete_isNoetherianRing
    {f : X ⟶ Y} (hY : Y.IsLocallyHuberStandard)
    (hnoeth : ∀ (A : Type u) [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
      [IsTopologicalRing A] [CompleteSpace A] [T2Space A] [IsHuberRing A] [DiscreteTopology A]
      (S : Pair A) (P : PairOfDefinition A) (hP : P.ringOfDefinition ≤ S.plus)
      (k : presentationLimitPreAdicSpace P S.plus
        S.isRingOfIntegralElements.isPowerBounded_of_mem hP ⟶ Y.obj),
      PreAdicSpace.IsOpenImmersion k → IsNoetherianRing A) :
    LocallyOfFinitePresentation f ↔ LocallyOfFiniteType f := by
  refine ⟨fun hf ↦ hf.locallyOfFiniteType,
    fun hf ↦ (locallyOfFinitePresentation_iff f).mpr fun x ↦ ?_⟩
  obtain ⟨V, hV, hfxV⟩ := isLocallyHuberStandard_iff.mp hY (f.hom.base x)
  obtain ⟨A, _, _, _, _, _, _, _, _, S, P, hP, ⟨eV⟩⟩ :=
    (isHuberStandardAffinoid_iff _).mp ((mem_propOpens_iff _).mp hV)
  have hsheafA := isSheaf_of_restrict_iso P hP eV
  let CY := ofRestrictIso S P hP hsheafA eV
  obtain ⟨TA, sA, hTA, -, CX, β, hβ, c₀, hc₀, hsq⟩ :=
    hf.exists_openImmersion_over_rationalLocalization CY x
      (ofRestrictIso_hom_base S P hP hsheafA eV hfxV)
  let CY₁ := CY.rationalLocalization TA sA hTA
  have : IsHuberStandard CY.Ring := (inferInstance : IsHuberStandard A)
  have : IsHuberStandard CY₁.Ring := .of_isTopologicallyFiniteType
    (isTopologicallyFiniteType_toRationalLocalizationHom
      CY.pairOfDefinition CY.le_plus CY.isSheaf CY.hom TA sA
      hTA).isTopologicallyFiniteType_toRingHom
  refine (locallyOfFinitePresentationAt_iff_exists_openImmersion_chart f x).mpr
    ⟨CY₁, CX, inferInstance, β, hβ, (fun _ ↦ ?_), c₀, hc₀, hsq⟩
  have : IsNoetherianRing CY₁.Ring :=
    hnoeth CY₁.Ring CY₁.pair CY₁.pairOfDefinition CY₁.le_plus CY₁.hom CY₁.isOpenImmersion
  have : DiscreteTopology CX.Ring := hβ.isTopologicallyFiniteType_toRingHom.discreteTopology
  exact RingHom.FinitePresentation.of_finiteType.mp
    hβ.isTopologicallyFiniteType_toRingHom.finiteType

/-- **Over an analytic target locally of Huber's standing class, `LocallyOfFinitePresentation` and
`LocallyOfFiniteType` coincide** (Huber 1996, §1.2): every discrete complete affinoid open of `Y`
is empty, hence has subsingleton (therefore noetherian) coordinate ring. -/
theorem locallyOfFinitePresentation_iff_locallyOfFiniteType_of_analyticPoints_eq_univ
    {f : X ⟶ Y} (hY : Y.IsLocallyHuberStandard) (ha : Y.obj.analyticPoints = Set.univ) :
    LocallyOfFinitePresentation f ↔ LocallyOfFiniteType f := by
  refine locallyOfFinitePresentation_iff_locallyOfFiniteType_of_forall_discrete_isNoetherianRing hY
    fun A _ _ _ _ _ _ _ _ S P hP k _ ↦ ?_
  rcases (spa S.plus).eq_empty_or_nonempty with hemp | ⟨a₁, ha₁⟩
  · have : Subsingleton A :=
      (spa_eq_empty_iff_subsingleton S.plus S.isRingOfIntegralElements).mp hemp
    infer_instance
  · have ha₀ : (⟨a₁, ha₁⟩ : presentationLimitPreAdicSpace P S.plus
        S.isRingOfIntegralElements.isPowerBounded_of_mem hP) ∈ (presentationLimitPreAdicSpace P
          S.plus S.isRingOfIntegralElements.isPowerBounded_of_mem hP).analyticPoints := by
      rw [← preimage_analyticPoints_of_isOpenImmersion k, ha]; exact Set.mem_univ _
    rw [analyticPoints_presentationLimitPreAdicSpace] at ha₀
    exact ((isAnalyticPoint_def _).mp ((mem_spaAnalytic_iff S.plus _).mp ha₀).2
      (isOpen_discrete _)).elim

/-- **Over an analytic target locally of Huber's standing class (`Y.IsAnalytic`),
`LocallyOfFinitePresentation` and `LocallyOfFiniteType` coincide** (Huber 1996, §1.2). -/
theorem locallyOfFinitePresentation_iff_locallyOfFiniteType_of_isAnalytic {f : X ⟶ Y}
    (hY : Y.IsLocallyHuberStandard) (ha : Y.IsAnalytic) :
    LocallyOfFinitePresentation f ↔ LocallyOfFiniteType f :=
  locallyOfFinitePresentation_iff_locallyOfFiniteType_of_analyticPoints_eq_univ hY
    ha.analyticPoints_eq_univ

namespace IsLocallyNoetherian

/-- **Over a locally noetherian target whose points are all analytic, `LocallyOfFinitePresentation`
and `LocallyOfFiniteType` coincide**. -/
theorem locallyOfFinitePresentation_iff_locallyOfFiniteType_of_analyticPoints_eq_univ
    {f : X ⟶ Y} (hY : Y.IsLocallyNoetherian) (ha : Y.obj.analyticPoints = Set.univ) :
    LocallyOfFinitePresentation f ↔ LocallyOfFiniteType f :=
  AdicSpace.locallyOfFinitePresentation_iff_locallyOfFiniteType_of_analyticPoints_eq_univ
    (hY.isLocallyHuberStandard_of_analyticPoints_eq_univ ha) ha

/-- **Over a locally noetherian analytic target (`Y.IsAnalytic`), `LocallyOfFinitePresentation` and
`LocallyOfFiniteType` coincide.** -/
theorem locallyOfFinitePresentation_iff_locallyOfFiniteType_of_isAnalytic {f : X ⟶ Y}
    (hY : Y.IsLocallyNoetherian) (ha : Y.IsAnalytic) :
    LocallyOfFinitePresentation f ↔ LocallyOfFiniteType f :=
  hY.locallyOfFinitePresentation_iff_locallyOfFiniteType_of_analyticPoints_eq_univ
    ha.analyticPoints_eq_univ

end IsLocallyNoetherian

/-- **Analytic-locus upgrade**: if `f : X ⟶ Y` is locally of finite type and `Y` is locally
noetherian, then `hf.isAdic.analyticLocusMap` is locally of finite presentation. -/
theorem LocallyOfFiniteType.locallyOfFinitePresentation_analyticLocusMap {f : X ⟶ Y}
    (hf : LocallyOfFiniteType f) (hY : Y.IsLocallyNoetherian) :
    LocallyOfFinitePresentation hf.isAdic.analyticLocusMap :=
  (locallyOfFinitePresentation_iff_locallyOfFiniteType_of_analyticPoints_eq_univ
    hY.isLocallyHuberStandard_analyticLocus
    (by rw [analyticLocus_obj, analyticPoints_analyticLocus])).mpr
    (hf.restrict hf.isAdic.analyticLocusMap_ι)

section Affinoid

/-- **Affinoid sufficient condition (presentation level)**: `comapOfPresentation ... φ` is locally
of finite presentation under `IsHuberStandard A`, `φ.IsTopologicallyFiniteType`, and
`DiscreteTopology A → φ.toRingHom.FinitePresentation`. -/
theorem locallyOfFinitePresentation_comapOfPresentation {A B : Type u} [CommRing A]
    [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A] [IsHuberStandard A] [CommRing B]
    [TopologicalSpace B] [IsTopologicalRing B] [IsHuberRing B]
    (S : Pair A) (P : PairOfDefinition A) (hS : P.ringOfDefinition ≤ S.plus)
    (hsheafS : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa S.plus))
      (presentationLimitPresheaf P S.plus))
    (T : Pair B) (P' : PairOfDefinition B) (hT : P'.ringOfDefinition ≤ T.plus)
    (hsheafT : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa T.plus))
      (presentationLimitPresheaf P' T.plus))
    (φ : Pair.Hom S T) (hφ : φ.IsTopologicallyFiniteType)
    (hfp : DiscreteTopology A → φ.toRingHom.FinitePresentation) :
    LocallyOfFinitePresentation (comapOfPresentation S P hS hsheafS T P' hT hsheafT φ) := by
  let CY := ofCompletion P hS hsheafS
  let CX := ofCompletion P' hT hsheafT
  have : IsHuberStandard CY.Ring := isHuberStandard_ofCompletion P hS hsheafS
  have hCY : PreAdicSpace.isAdic CY.space :=
    isAdic_presentationLimitPreAdicSpace CY.pairOfDefinition CY.pair.plus _ CY.le_plus CY.isSheaf
  have hCX : PreAdicSpace.isAdic CX.space :=
    isAdic_presentationLimitPreAdicSpace CX.pairOfDefinition CX.pair.plus _ CX.le_plus CX.isSheaf
  let eY : (⟨CY.space, hCY⟩ : AdicSpace.{u}) ≅ ofPresentation S P hS hsheafS :=
    ObjectProperty.isoMk _ (asIso CY.hom)
  let eX : (⟨CX.space, hCX⟩ : AdicSpace.{u}) ≅ ofPresentation T P' hT hsheafT :=
    ObjectProperty.isoMk _ (asIso CX.hom)
  let ψ := ofCompletionMap P hS hsheafS P' hT hsheafT φ
  let g : (⟨CX.space, hCX⟩ : AdicSpace.{u}) ⟶ ⟨CY.space, hCY⟩ := ObjectProperty.homMk
    (presentationLimitPreAdicSpaceComap ψ.toRingHom ψ.continuous_toRingHom ψ.map_mem_plus
      CY.pair.isRingOfIntegralElements.isPowerBounded_of_mem
      CX.pair.isRingOfIntegralElements.isPowerBounded_of_mem CY.le_plus CX.le_plus CX.isSheaf)
  have hg : LocallyOfFinitePresentation g :=
    locallyOfFinitePresentation_presentationLimitPreAdicSpaceComap
      CY.pairOfDefinition CX.pairOfDefinition CY.le_plus CX.le_plus CX.isSheaf hCY ψ
      (isTopologicallyFiniteType_ofCompletionMap P hS hsheafS P' hT hsheafT φ hφ)
      fun _ ↦ finitePresentation_ofCompletionMap_of_discreteTopology P hS hsheafS P' hT hsheafT φ
        hφ hfp
  have hsq : eX.hom ≫ comapOfPresentation S P hS hsheafS T P' hT hsheafT φ = g ≫ eY.hom := by
    ext1
    dsimp only [eX, eY, g, ψ]
    rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
      ObjectProperty.isoMk_hom, ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom,
      ObjectProperty.homMk_hom, asIso_hom, asIso_hom, comapOfPresentation_hom,
      ← presentationLimitPreAdicSpacePairComap_def, ← pairComap]
    exact (pairComap_ofCompletionMap_comp_hom P hS hsheafS P' hT hsheafT φ).symm
  exact (MorphismProperty.cancel_left_of_respectsIso @LocallyOfFinitePresentation.{u}
    eX.hom _).mp (hsq ▸ (MorphismProperty.cancel_right_of_respectsIso
      @LocallyOfFinitePresentation.{u} _ eY.hom).mpr hg)

/-- **Affinoid sufficient condition**: `comapOfPair hS hT φ` is locally of finite presentation
under `IsHuberStandard A`, `φ.IsTopologicallyFiniteType`, and
`DiscreteTopology A → φ.toRingHom.FinitePresentation`. -/
theorem locallyOfFinitePresentation_comapOfPair {A B : Type u} [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] [IsHuberRing A] [IsHuberStandard A] [CommRing B] [TopologicalSpace B]
    [IsTopologicalRing B] [IsHuberRing B] {S : Pair A} {T : Pair B}
    (hS : IsSheafyForEveryPresentation S.plus) (hT : IsSheafyForEveryPresentation T.plus)
    (φ : Pair.Hom S T) (hφ : φ.IsTopologicallyFiniteType)
    (hfp : DiscreteTopology A → φ.toRingHom.FinitePresentation) :
    LocallyOfFinitePresentation (comapOfPair hS hT φ) := by
  obtain ⟨P, hP, _⟩ := hS.exists_compatible_isSheaf
  obtain ⟨P', hP', _⟩ := hT.exists_compatible_isSheaf
  exact (comapOfPair_iff_comapOfPresentation LocallyOfFinitePresentation hS hT P hP P' hP' φ).mpr
    (locallyOfFinitePresentation_comapOfPresentation _ _ _ _ _ _ _ _ φ hφ hfp)

/-- **Affinoid sufficient condition over a Tate ring in Huber's standing class**: for `A` Tate in
Huber's standing class and `φ` topologically of finite type, `comapOfPair hS hT φ` is locally of
finite presentation. -/
theorem locallyOfFinitePresentation_comapOfPair_of_isTateRing {A B : Type u} [CommRing A]
    [TopologicalSpace A] [IsTopologicalRing A] [IsTateRing A] [IsHuberStandard A]
    [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsHuberRing B]
    {S : Pair A} {T : Pair B}
    (hS : IsSheafyForEveryPresentation S.plus) (hT : IsSheafyForEveryPresentation T.plus)
    (φ : Pair.Hom S T) (hφ : φ.IsTopologicallyFiniteType) :
    LocallyOfFinitePresentation (comapOfPair hS hT φ) := by
  obtain ⟨P, hP, _⟩ := hS.exists_compatible_isSheaf
  obtain ⟨P', hP', _⟩ := hT.exists_compatible_isSheaf
  rw [comapOfPair_iff_comapOfPresentation LocallyOfFinitePresentation hS hT P hP P' hP' φ]
  exact (locallyOfFinitePresentation_iff_locallyOfFiniteType_of_analyticPoints_eq_univ
    (IsLocallyHuberStandard.spa P S.plus S.isRingOfIntegralElements.isPowerBounded_of_mem hP
      (hS.isSheaf P hP))
    (analyticPoints_presentationLimitPreAdicSpace_of_isTateRing P S.plus
      S.isRingOfIntegralElements.isPowerBounded_of_mem hP)).mpr
    (locallyOfFiniteType_comapOfPresentation S P hP _ T P' hP' _ φ hφ)

/-- **Discrete descent for `LocallyOfFinitePresentation`**: over discrete rings, if
`comapOfPair hS hT φ` is locally of finite presentation then `φ.toRingHom.FinitePresentation`. -/
theorem LocallyOfFinitePresentation.finitePresentation_of_discreteTopology {A B : Type u}
    [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [DiscreteTopology A] [CommRing B]
    [TopologicalSpace B] [IsTopologicalRing B] [DiscreteTopology B] {S : Pair A} {T : Pair B}
    {hS : IsSheafyForEveryPresentation S.plus} {hT : IsSheafyForEveryPresentation T.plus}
    {φ : Pair.Hom S T} (hf : LocallyOfFinitePresentation (comapOfPair hS hT φ)) :
    φ.toRingHom.FinitePresentation := by
  obtain ⟨P, hP, _⟩ := hS.exists_compatible_isSheaf
  obtain ⟨P', hP', _⟩ := hT.exists_compatible_isSheaf
  have hsheafA := hS.isSheaf P hP
  have hq :=
    (comapOfPair_iff_comapOfPresentation LocallyOfFinitePresentation hS hT P hP P' hP' φ).mp hf
  let CA := ofDiscrete S P hP hsheafA
  refine PreAdicSpace.ringHom_prop_of_forall_rational_chart_discrete
    RingHom.finitePresentation_stableUnderComposition RingHom.finitePresentation_respectsIso
    RingHom.finitePresentation_holdsForLocalizationAway
    RingHom.finitePresentation_ofLocalizationSpanTarget
    P hP hsheafA P' hP' (hT.isSheaf P' hP') φ fun y ↦ ?_
  obtain ⟨TA, sA, hTA, -, -, CX, β, hβ, hβ_fp, c₀, hc₀, hsq⟩ :=
    hq.exists_openImmersion_over_rationalLocalization CA y
      (by dsimp only [CA]; rw [PreAdicSpace.id_base_apply])
  have hDisc₁ : DiscreteTopology (CA.rationalLocalization TA sA hTA).Ring :=
    (isTopologicallyFiniteType_toRationalLocalizationHom
      CA.pairOfDefinition CA.le_plus CA.isSheaf CA.hom TA sA
      hTA).isTopologicallyFiniteType_toRingHom.discreteTopology
  rw [comapOfPresentation_hom] at hsq
  exact ⟨TA, sA, hTA, CX, hβ.isTopologicallyFiniteType_toRingHom.discreteTopology, β, hβ_fp hDisc₁,
    c₀, hc₀, hsq⟩

/-- **Discrete affinoid comparison for `LocallyOfFinitePresentation`**:
`LocallyOfFinitePresentation (comapOfPair hS hT φ) ↔ φ.toRingHom.FinitePresentation` for
`Pair.discrete A` and `Pair.discrete B`. -/
theorem locallyOfFinitePresentation_comapOfPair_discrete_iff {A B : Type u} [CommRing A]
    [TopologicalSpace A] [IsTopologicalRing A] [DiscreteTopology A] [CommRing B]
    [TopologicalSpace B] [IsTopologicalRing B] [DiscreteTopology B]
    (hS : IsSheafyForEveryPresentation (Pair.discrete A).plus)
    (hT : IsSheafyForEveryPresentation (Pair.discrete B).plus)
    (φ : Pair.Hom (Pair.discrete A) (Pair.discrete B)) :
    LocallyOfFinitePresentation (comapOfPair hS hT φ) ↔ φ.toRingHom.FinitePresentation :=
  ⟨fun hf ↦ hf.finitePresentation_of_discreteTopology, fun hφ ↦
    locallyOfFinitePresentation_comapOfPair hS hT φ
      (Pair.Hom.isTopologicallyFiniteType_iff_finiteType_discrete.mpr
        (RingHom.FiniteType.of_finitePresentation hφ))
      fun _ ↦ hφ⟩

end Affinoid

end TauCeti.AdicSpace
