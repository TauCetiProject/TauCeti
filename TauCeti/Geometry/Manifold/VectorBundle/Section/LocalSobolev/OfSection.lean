/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.OfSection.ChartComponent
public import TauCeti.Geometry.Manifold.VectorBundle.Section.LocalSobolev

/-!
# Local `H^{s,p}` regularity of distributional sections, read in a chart

Let `M` be a manifold without boundary modelled on a finite-dimensional real inner product space
`E`, and `u` a locally integrable section of a vector bundle `W` with fibre `G`. Read in a
restriction of the preferred chart at `α` and the preferred frame of the dual-density bundle, the
distributional section `TauCeti.BundleDistribution.ofSection I G u` is the regular distribution of
the reading of `u` (`TauCeti.BundleDistribution.chartComponent_ofSection`). Hence, for
`1 < p < ∞`, it is `H^{s,p}` near `x` exactly when every real component of the reading of `u` is
`H^{s,p}` near the image of `x` (`TauCeti.BundleDistribution.isLocallyMemSobolevAt_ofSection_iff`).
-/

public section

noncomputable section

open Set Filter Function Bundle MeasureTheory TopologicalSpace Module
open scoped ENNReal NNReal Manifold ContDiff Distributions Topology CompactConvergenceCLM

namespace TauCeti.BundleDistribution

open BundleTest

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)]
  [∀ x, TopologicalSpace (W x)] [TopologicalSpace (TotalSpace G W)]
  [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W I]

/-- **Local `H^{s,p}` regularity of a section, read in a chart.** Let `1 < p < ∞`, `u` a locally
integrable section of `W` and `c` a restriction of the preferred chart at `α` to the base set of
the preferred frame of the dual-density bundle. At a point `x` of the source of `c`, the
distributional section of `u` is `H^{s,p}` near `x` exactly when every real component
`y ↦ ℓ (u read at y)` of the reading of `u` at `α` is `H^{s,p}` near `c x`. -/
theorem isLocallyMemSobolevAt_ofSection_iff {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) {s : ℝ} {u : (x : M) → W x} (hu : LocallyIntegrableSection I G u)
    {α : M} {c : OpenPartialHomeomorph M E} (hc : ContMDiffOn I 𝓘(ℝ, E) ∞ c c.source)
    (hcs : ContMDiffOn 𝓘(ℝ, E) I ∞ c.symm c.target)
    (hct : c.source ⊆ (trivializationAt (G →L[ℝ] ℝ)
      (fun x ↦ W x →L[ℝ] DensityBundle I M x) α).baseSet)
    (hcα : ∀ x ∈ c.source, c x = extChartAt I α x) {x : M} (hx : x ∈ c.source) :
    IsLocallyMemSobolevAt s p (ofSection I G u) x ↔ ∀ ℓ : G →L[ℝ] ℝ,
      (Distribution.ofFun ⟨c.target, c.open_target⟩
        (fun y ↦ (ℓ (FirstJetBundle.localRep I G u α y) : ℂ)) volume ⊤).IsLocallyMemSobolevAt
          s p (c x) := by
  rw [isLocallyMemSobolevAt_iff hp hp_top _ hc hcs hct hx]
  simp only [chartComponent_ofSection c hc hct hcα hu,
    Distribution.isLocallyMemSobolevAt_ofFun_iff_volume]

end TauCeti.BundleDistribution
