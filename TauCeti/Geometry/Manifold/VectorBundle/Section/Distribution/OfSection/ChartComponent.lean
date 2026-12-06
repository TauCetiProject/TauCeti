/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.ChartComponent
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.OfSection
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.OfSection.DoubleDual

/-!
# Chart components of the distributional section of a section

Let `u` be a locally integrable section of a smooth vector bundle `W → M` with model fibre `G`
(`TauCeti.LocallyIntegrableSection`), and `TauCeti.BundleDistribution.ofSection I G u` its
distributional section. In a restriction `c` of the preferred chart at `α` and the preferred frame
of the dual-density bundle `W →L |Λ|`, the component of `ofSection I G u` along a covector
`v : G →L[ℝ] ℝ` (`Bundle.Trivialization.chartComponent`) is the regular distribution of
`y ↦ v (u read at y)`, Mathlib's `Distribution.ofFun`, for the Haar measure of the fixed basis of
the model (`TauCeti.chartComponent_ofSection`). This is the form in which local regularity of
`ofSection I G u` (`TauCeti.BundleTest.IsLocallySobolevAt`) is read off from the readings of `u`.

As a consequence, `ofSection` determines a locally integrable section almost everywhere: two
locally integrable sections with the same distributional section have readings agreeing almost
everywhere in every preferred chart
(`TauCeti.BundleDistribution.localRep_ae_eq_of_ofSection_eq`,
`TauCeti.BundleDistribution.ofSection_eq_ofSection_iff`), since `Distribution.ofFun` is injective
on locally integrable functions modulo null sets. On continuous sections `ofSection` is injective
(`TauCeti.BundleDistribution.ofSection_injective_of_continuous`): the chart readings of a
continuous section are continuous on the chart target
(`TauCeti.continuousOn_localRep_baseSetChart_target`). Applied to the dual-density bundle, this
says that a dual-density test `φ` is determined by its pairings `u ↦ ∫ φ (u)` with the bundle
tests (`TauCeti.BundleTest.ofSectionApplyCLM_injective`).
-/

public section

noncomputable section

open Bundle Set MeasureTheory
open scoped Manifold ContDiff Distributions

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)]
  [∀ x, TopologicalSpace (W x)] [TopologicalSpace (TotalSpace G W)]
  [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W I]
  {u : (x : M) → W x} {α : M} (c : OpenPartialHomeomorph M E)
  (hc : ContMDiffOn I 𝓘(ℝ, E) ∞ c c.source)
  (hct : c.source ⊆ (trivializationAt (G →L[ℝ] ℝ)
    (fun x ↦ W x →L[ℝ] DensityBundle I M x) α).baseSet)

/-- **Chart components of `ofSection`.** In a restriction `c` of the preferred chart at `α` and the
preferred frame of the dual-density bundle, the component along `v` of the distributional section
of a locally integrable section `u` is the regular distribution of `y ↦ v (u read at y)`, for the
Haar measure of the fixed basis of the model. -/
theorem chartComponent_ofSection (hcα : ∀ x ∈ c.source, c x = extChartAt I α x)
    (hu : LocallyIntegrableSection I G u) (v : G →L[ℝ] ℝ) :
    (trivializationAt (G →L[ℝ] ℝ) (fun x ↦ W x →L[ℝ] DensityBundle I M x) α).chartComponent
        c hc hct (BundleDistribution.ofSection I G u) v =
      Distribution.ofFun ⟨c.target, c.open_target⟩
        (fun y ↦ (v (FirstJetBundle.localRep I G u α y) : ℂ)) (Module.finBasis ℝ E).addHaar ⊤ := by
  have hloc : LocallyIntegrableOn (fun y ↦ (v (FirstJetBundle.localRep I G u α y) : ℂ)) c.target
      (Module.finBasis ℝ E).addHaar :=
    ((Complex.ofRealCLM.comp v).locallyIntegrableOn_comp
      (hu.locallyIntegrableOn_target c hct hcα))
  ext φ
  rw [Bundle.Trivialization.chartComponent_apply,
    ← Bundle.Trivialization.chartDistributionCLM_apply_apply,
    chartDistributionCLM_ofSection_apply_apply c hc hct hcα hu, Distribution.ofFun_apply hloc,
    ← integral_complex_ofReal]
  simp [Complex.real_smul]

omit [MeasurableSpace E] [BorelSpace E] [T2Space M] [SigmaCompactSpace M]
  [FiniteDimensional ℝ G] [ContMDiffVectorBundle ∞ G W I] in
/-- A continuous section has a continuous coordinate representative on the target of the
preferred chart restricted to the dual-density frame. -/
theorem continuousOn_localRep_baseSetChart_target
    (hu : Continuous fun y ↦ TotalSpace.mk' G y (u y)) (x : M) :
    ContinuousOn (FirstJetBundle.localRep I G u x)
      (baseSetChart (G →L[ℝ] ℝ) I (fun y ↦ W y →L[ℝ] DensityBundle I M y) x).target := by
  let V := fun y ↦ W y →L[ℝ] DensityBundle I M y
  let d := baseSetChart (G →L[ℝ] ℝ) I V x
  have hdt := baseSetChart_source_subset (F := G →L[ℝ] ℝ) (I := I) V x
  have hdα := eqOn_baseSetChart_extChartAt (F := G →L[ℝ] ℝ) (I := I) V x
  let τ := trivializationAt G W x
  have hcoord : ContinuousOn (fun y ↦ (τ ⟨y, u y⟩).2) τ.baseSet :=
    (τ.continuousOn.comp hu.continuousOn fun _ hy ↦ τ.mem_source.2 hy).snd
  refine (hcoord.comp d.continuousOn_symm fun _ hy ↦
    (source_subset_of_subset_baseSet d hdt (d.map_target hy)).2).congr fun y hy ↦ ?_
  rw [FirstJetBundle.localRep_apply, ← symm_eq_extChartAt_symm d hdt hdα hy,
    Function.comp_apply]

/-- **A locally integrable section is determined almost everywhere by its distributional
section.** If two locally integrable sections `u` and `v` have the same distributional section,
their readings in the preferred chart and trivialization at every point `α` agree almost
everywhere where they are defined. This is the converse of
`TauCeti.BundleDistribution.ofSection_congr_ae`, and the bundle analogue of Mathlib's
`Distribution.ofFun_injective`. -/
theorem BundleDistribution.localRep_ae_eq_of_ofSection_eq {v : (x : M) → W x}
    (hu : LocallyIntegrableSection I G u) (hv : LocallyIntegrableSection I G v)
    (h : BundleDistribution.ofSection I G u = BundleDistribution.ofSection I G v) (α : M) :
    FirstJetBundle.localRep I G u α =ᵐ[(Module.finBasis ℝ E).addHaar.restrict
      ((extChartAt I α).target ∩ (extChartAt I α).symm ⁻¹' (trivializationAt G W α).baseSet)]
      FirstJetBundle.localRep I G v α := by
  let V := fun y ↦ W y →L[ℝ] DensityBundle I M y
  let d := baseSetChart (G →L[ℝ] ℝ) I V α
  have hd : ContMDiffOn I 𝓘(ℝ, E) ∞ d d.source := contMDiffOn_baseSetChart V α
  have hdt := baseSetChart_source_subset (F := G →L[ℝ] ℝ) (I := I) V α
  have hdα := eqOn_baseSetChart_extChartAt (F := G →L[ℝ] ℝ) (I := I) V α
  let b := Module.finBasis ℝ G
  -- Every coordinate of the two readings agrees almost everywhere on the target of `d`, since the
  -- chart components of the two distributional sections are the regular distributions of these
  -- coordinates.
  have hcoord (j : Fin (Module.finrank ℝ G)) :
      (fun y ↦ (b.coord j (FirstJetBundle.localRep I G u α y) : ℂ))
        =ᵐ[(Module.finBasis ℝ E).addHaar.restrict d.target]
          fun y ↦ (b.coord j (FirstJetBundle.localRep I G v α y) : ℂ) := by
    let a : G →L[ℝ] ℝ := (b.coord j).toContinuousLinearMap
    have heq := congrArg (fun T ↦ (trivializationAt (G →L[ℝ] ℝ) V α).chartComponent
      d hd hdt T a) h
    rw [chartComponent_ofSection d hd hdt hdα hu, chartComponent_ofSection d hd hdt hdα hv] at heq
    exact Distribution.ofFun_injective
      ((Complex.ofRealCLM.comp a).locallyIntegrableOn_comp
        (hu.locallyIntegrableOn_target d hdt hdα))
      ((Complex.ofRealCLM.comp a).locallyIntegrableOn_comp
        (hv.locallyIntegrableOn_target d hdt hdα)) heq
  -- Where the readings at `α` are defined lies in the target of `d`.
  have hsub : (extChartAt I α).target ∩ (extChartAt I α).symm ⁻¹' (trivializationAt G W α).baseSet ⊆
      d.target := by
    rw [baseSetChart_target, hom_trivializationAt_baseSet, DensityBundle.baseSet_trivializationAt]
    exact fun y hy ↦ ⟨hy.1, hy.2, by
      rw [← extChartAt_source I]; exact (extChartAt I α).map_target hy.1⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (ae_all_iff.2 hcoord)] with y hy
  exact b.ext_elem fun j ↦ Complex.ofReal_injective (hy j)

/-- The native distributional section determines a continuous section pointwise. -/
theorem BundleDistribution.ofSection_injective_of_continuous {v : (x : M) → W x}
    (hu : Continuous fun x ↦ TotalSpace.mk' G x (u x))
    (hv : Continuous fun x ↦ TotalSpace.mk' G x (v x))
    (h : BundleDistribution.ofSection I G u = BundleDistribution.ofSection I G v) : u = v := by
  funext x
  let V := fun y ↦ W y →L[ℝ] DensityBundle I M y
  let d := baseSetChart (G →L[ℝ] ℝ) I V x
  have hdα := eqOn_baseSetChart_extChartAt (F := G →L[ℝ] ℝ) (I := I) V x
  have hx : x ∈ d.source := mem_baseSetChart_source V x
  -- The readings at `x` agree almost everywhere, hence everywhere on the open target of `d`, being
  -- continuous there.
  have hae := ae_restrict_of_ae_restrict_of_subset
    (target_subset_inter_preimage_baseSet d (baseSetChart_source_subset _ x) hdα)
    (BundleDistribution.localRep_ae_eq_of_ofSection_eq (hu.locallyIntegrableSection I)
      (hv.locallyIntegrableSection I) h x)
  have hy := Measure.eqOn_open_of_ae_eq hae d.open_target
    (continuousOn_localRep_baseSetChart_target hu x)
    (continuousOn_localRep_baseSetChart_target hv x) (d.map_source hx)
  rw [hdα hx, FirstJetBundle.localRep_extChartAt I G u (mem_chart_source H x),
    FirstJetBundle.localRep_extChartAt I G v (mem_chart_source H x)] at hy
  exact ((trivializationAt G W x).continuousLinearEquivAt ℝ x
    (FiberBundle.mem_baseSet_trivializationAt' x)).injective
    (by simpa only [Trivialization.continuousLinearEquivAt_apply] using hy)

/-- **Distributional sections of locally integrable sections.** Two locally integrable sections
have the same distributional section exactly when their readings in every preferred chart and
trivialization agree almost everywhere where they are defined. -/
theorem BundleDistribution.ofSection_eq_ofSection_iff {v : (x : M) → W x}
    (hu : LocallyIntegrableSection I G u) (hv : LocallyIntegrableSection I G v) :
    BundleDistribution.ofSection I G u = BundleDistribution.ofSection I G v ↔
      ∀ α, FirstJetBundle.localRep I G u α =ᵐ[(Module.finBasis ℝ E).addHaar.restrict
        ((extChartAt I α).target ∩ (extChartAt I α).symm ⁻¹' (trivializationAt G W α).baseSet)]
        FirstJetBundle.localRep I G v α :=
  ⟨BundleDistribution.localRep_ae_eq_of_ofSection_eq hu hv, BundleDistribution.ofSection_congr_ae⟩

/-- **A dual-density test is determined by its pairings with the bundle tests**: if
`∫ φ (u) = ∫ ψ (u)` for every bundle test `u` of `W`, then `φ = ψ`. Through the identification of
the bundle tests of `W` with the dual-density tests of `Hom(W, |Λ|)`
(`TauCeti.DualDensityTest.doubleDualEquiv`), the hypothesis says that `φ` and `ψ`, as continuous
sections of `Hom(W, |Λ|)`, have the same distributional section. -/
theorem BundleTest.ofSectionApplyCLM_injective :
    Function.Injective (BundleTest.ofSectionApplyCLM (I := I) (F := G) (V := W)) := by
  intro φ ψ h
  have h' : BundleDistribution.ofSection I (G →L[ℝ] ℝ) ⇑φ =
      BundleDistribution.ofSection I (G →L[ℝ] ℝ) ⇑ψ := by
    refine DFunLike.ext _ _ fun χ ↦ ?_
    -- The pairing of `φ` with `u` is the distributional section of `φ` at the test of `u`.
    have key (φ : DualDensityTest I M G W) (u : BundleTest I G W) :
        BundleTest.ofSectionApplyCLM φ u = BundleDistribution.ofSection I (G →L[ℝ] ℝ) ⇑φ
          (DualDensityTest.doubleDualEquiv.symm u) :=
      (BundleTest.ofSectionApplyCLM_apply φ u).trans
        (BundleDistribution.ofSection_apply_eq_ofSection_doubleDualEquiv_symm u φ)
    have hχ := DFunLike.congr_fun h (DualDensityTest.doubleDualEquiv χ)
    rwa [key, key, ContinuousLinearEquiv.symm_apply_apply] at hχ
  exact BundleTest.ext fun x ↦ congrFun (BundleDistribution.ofSection_injective_of_continuous
    φ.contMDiff.continuous ψ.contMDiff.continuous h') x

end TauCeti
