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

Since regular distributions determine locally integrable functions almost everywhere
(`Distribution.ofFun_injective`), and continuous functions agreeing almost everywhere on an open
set agree there, a continuous section is determined by its distributional section
(`TauCeti.BundleDistribution.eq_of_ofSection_eq`).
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

/-- **Continuous sections are determined by their distributional sections.** Two continuous
sections of `W` with the same distributional section are equal. -/
theorem BundleDistribution.eq_of_ofSection_eq {u v : (x : M) → W x}
    (hu : Continuous fun x ↦ TotalSpace.mk' G x (u x))
    (hv : Continuous fun x ↦ TotalSpace.mk' G x (v x))
    (h : BundleDistribution.ofSection I G u = BundleDistribution.ofSection I G v) : u = v := by
  funext x
  set c := baseSetChart (G →L[ℝ] ℝ) I (fun y ↦ W y →L[ℝ] DensityBundle I M y) x
  have hc : ContMDiffOn I 𝓘(ℝ, E) ∞ c c.source := contMDiffOn_baseSetChart _ x
  have hct : c.source ⊆
      (trivializationAt (G →L[ℝ] ℝ) (fun y ↦ W y →L[ℝ] DensityBundle I M y) x).baseSet :=
    baseSetChart_source_subset _ x
  have hcα : ∀ y ∈ c.source, c y = extChartAt I x y := fun y _ ↦ by rw [coe_baseSetChart]
  have hT := target_subset_inter_preimage_baseSet c hct hcα
  have hxc : c x ∈ c.target := c.map_source (mem_baseSetChart_source _ x)
  -- Along every covector `ℓ`, the readings at `x` have the same regular distribution on the chart
  -- target, so, being continuous there, they agree at `c x`.
  have hread (ℓ : G →L[ℝ] ℝ) : ℓ (FirstJetBundle.localRep I G u x (c x)) =
      ℓ (FirstJetBundle.localRep I G v x (c x)) := by
    have hae := Distribution.ofFun_injective
      ((Complex.ofRealCLM.comp ℓ).locallyIntegrableOn_comp
        ((hu.locallyIntegrableSection I).locallyIntegrableOn_target c hct hcα))
      ((Complex.ofRealCLM.comp ℓ).locallyIntegrableOn_comp
        ((hv.locallyIntegrableSection I).locallyIntegrableOn_target c hct hcα))
      ((chartComponent_ofSection c hc hct hcα (hu.locallyIntegrableSection I) ℓ).symm.trans
        (by rw [h]; exact chartComponent_ofSection c hc hct hcα (hv.locallyIntegrableSection I) ℓ))
    have hcont {s : (x : M) → W x} (hs : Continuous fun x ↦ TotalSpace.mk' G x (s x)) :
        ContinuousOn (fun y ↦ (ℓ (FirstJetBundle.localRep I G s x y) : ℂ)) c.target :=
      (Complex.ofRealCLM.comp ℓ).continuous.comp_continuousOn
        ((hs.continuousOn_localRep I x).mono hT)
    simpa using Measure.eqOn_open_of_ae_eq hae c.open_target (hcont hu) (hcont hv) hxc
  -- The readings at `c x` are the values at `x` in the trivialization at `x`.
  have htriv : (trivializationAt G W x ⟨x, u x⟩).2 = (trivializationAt G W x ⟨x, v x⟩).2 := by
    rw [← FirstJetBundle.localRep_extChartAt I G u (mem_chart_source H x),
      ← FirstJetBundle.localRep_extChartAt I G v (mem_chart_source H x),
      ← hcα x (mem_baseSetChart_source _ x)]
    exact (Module.finBasis ℝ G).ext_elem_iff.2 fun j ↦ by
      simpa using hread (LinearMap.toContinuousLinearMap ((Module.finBasis ℝ G).coord j))
  have hx := FiberBundle.mem_baseSet_trivializationAt' (F := G) (E := W) x
  rw [← (trivializationAt G W x).symm_apply_apply_mk hx (u x),
    ← (trivializationAt G W x).symm_apply_apply_mk hx (v x), htriv]

end TauCeti
