/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.ChartComponent
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.OfSection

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

/-- The native distributional section determines a continuous section pointwise. -/
theorem BundleDistribution.ofSection_injective_of_continuous {v : (x : M) → W x}
    (hu : Continuous fun x ↦ TotalSpace.mk' G x (u x))
    (hv : Continuous fun x ↦ TotalSpace.mk' G x (v x))
    (h : BundleDistribution.ofSection I G u = BundleDistribution.ofSection I G v) : u = v := by
  funext x
  let V := fun y ↦ W y →L[ℝ] DensityBundle I M y
  let d := baseSetChart (G →L[ℝ] ℝ) I V x
  have hd : ContMDiffOn I 𝓘(ℝ, E) ∞ d d.source := contMDiffOn_baseSetChart V x
  have hdt := baseSetChart_source_subset (F := G →L[ℝ] ℝ) (I := I) V x
  have hdα := eqOn_baseSetChart_extChartAt (F := G →L[ℝ] ℝ) (I := I) V x
  have hx : x ∈ d.source := mem_baseSetChart_source V x
  have hcont {w : (y : M) → W y} (hw : Continuous fun y ↦ TotalSpace.mk' G y (w y)) :
      ContinuousOn (FirstJetBundle.localRep I G w x) d.target := by
    let τ := trivializationAt G W x
    have hcoord : ContinuousOn (fun y ↦ (τ ⟨y, w y⟩).2) τ.baseSet :=
      (τ.continuousOn.comp hw.continuousOn fun _ hy ↦ τ.mem_source.2 hy).snd
    refine (hcoord.comp d.continuousOn_symm fun _ hy ↦
      (source_subset_of_subset_baseSet d hdt (d.map_target hy)).2).congr fun y hy ↦ ?_
    rw [FirstJetBundle.localRep_apply, ← symm_eq_extChartAt_symm d hdt hdα hy]
    rfl
  let b := Module.finBasis ℝ G
  apply ((trivializationAt G W x).continuousLinearEquivAt ℝ x
    (FiberBundle.mem_baseSet_trivializationAt' x)).injective
  apply b.repr.injective
  ext j
  let a : G →L[ℝ] ℝ := (b.coord j).toContinuousLinearMap
  have heq := congrArg (fun T ↦ (trivializationAt (G →L[ℝ] ℝ) V x).chartComponent
    d hd hdt T a) h
  rw [chartComponent_ofSection d hd hdt hdα (hu.locallyIntegrableSection I),
    chartComponent_ofSection d hd hdt hdα (hv.locallyIntegrableSection I)] at heq
  have hcu := (Complex.ofRealCLM.comp a).continuous.continuousOn.comp (hcont hu) (mapsTo_univ _ _)
  have hcv := (Complex.ofRealCLM.comp a).continuous.continuousOn.comp (hcont hv) (mapsTo_univ _ _)
  have hae := Distribution.ofFun_injective (hcu.locallyIntegrableOn d.open_target.measurableSet)
    (hcv.locallyIntegrableOn d.open_target.measurableSet) heq
  have hy := Measure.eqOn_open_of_ae_eq hae d.open_target hcu hcv (d.map_source hx)
  have hxd : (extChartAt I x).symm (d x) = x :=
    (symm_eq_extChartAt_symm d hdt hdα (d.map_source hx)).symm.trans (d.left_inv hx)
  have hcoord {w : (y : M) → W y} :
      FirstJetBundle.localRep I G w x (d x) = (trivializationAt G W x ⟨x, w x⟩).2 :=
    (FirstJetBundle.localRep_apply I G w x (d x)).trans
      (congrArg (fun y ↦ (trivializationAt G W x ⟨y, w y⟩).2) hxd)
  apply Complex.ofReal_injective
  simpa only [Function.comp_apply, ContinuousLinearMap.comp_apply, hcoord, a,
    LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply,
    Trivialization.continuousLinearEquivAt_apply] using hy

end TauCeti
