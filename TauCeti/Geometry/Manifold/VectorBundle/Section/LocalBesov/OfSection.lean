/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Holder.Distribution
public import TauCeti.Analysis.Holder.Little.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.OfSection.ChartComponent
public import TauCeti.Geometry.Manifold.VectorBundle.Section.LocalBesov
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.LittleBesov
import TauCeti.Analysis.Holder.Little.Distribution
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Local Besov and Hölder–Zygmund regularity of distributional sections, read in a chart

Let `M` be a manifold without boundary modelled on a finite-dimensional real inner product space
`E`, and `u` a locally integrable section of a vector bundle `W` with fibre `G`. Read in a
restriction `c` of the preferred chart at `α` and the preferred frame of the dual-density bundle,
the distributional section `TauCeti.BundleDistribution.ofSection I G u` is the regular
distribution of the reading of `u` (`TauCeti.chartComponent_ofSection`). Hence it is `B^s_{p,q}`
near `x` exactly when every real component of the reading of `u` is `B^s_{p,q}` near `c x`
(`TauCeti.BundleDistribution.isLocallyMemBesovAt_ofSection_iff`).

For `p = q = ∞` and `s = k + α'` with `0 < α' < 1` this is local membership in the Hölder–Zygmund
space `𝒞^{k+α'}`, which is local `C^{k,α'}` regularity
(`Distribution.isLocallyMemBesovAt_iff_isLocallyCkHolderAt`). For a continuous section `u` this
reads: `ofSection I G u` is `𝒞^{k+α'}` near `x` exactly when the reading of `u` itself is `C^k`
on a neighbourhood of `c x` on which its `k`-th derivative is `α'`-Hölder
(`TauCeti.BundleDistribution.isLocallyMemBesovAt_ofSection_iff_contDiffOn`). Continuity is what
makes the reading, and not only its class almost everywhere, regular.

The same holds for the little Besov spaces `b^s_{p,∞}`, the closures of the Schwartz functions
(`TauCeti.BundleDistribution.isLocallyMemLittleBesovAt_ofSection_iff`). For a continuous section
`u`, `ofSection I G u` is locally in the little Hölder–Zygmund space `c^{k+α'}` near `x` exactly
when the reading of `u` is `C^k` on a neighbourhood of `c x` on which its `k`-th derivative has
`α'`-Hölder quotients tending to zero at small scales
(`TauCeti.BundleDistribution.isLocallyMemLittleBesovAt_ofSection_iff_contDiffOn`).

## References

* M. E. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI*, September 2008,
  Lecture I, (3.32)–(3.34) (the Zygmund spaces and the Hölder spaces).
* H. Triebel, *Theory of Function Spaces*, Birkhäuser, 1983, §3.2.2 (Besov spaces on manifolds,
  defined chart by chart).
-/

public section

noncomputable section

open Set Filter Bundle MeasureTheory
open scoped ENNReal NNReal Manifold ContDiff Distributions Topology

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
  {φ : ContDiffBump (0 : E)} {u : (x : M) → W x} {α : M} {c : OpenPartialHomeomorph M E}
  (hc : ContMDiffOn I 𝓘(ℝ, E) ∞ c c.source) (hcs : ContMDiffOn 𝓘(ℝ, E) I ∞ c.symm c.target)
  (hct : c.source ⊆ (trivializationAt (G →L[ℝ] ℝ)
    (fun x ↦ W x →L[ℝ] DensityBundle I M x) α).baseSet)
  (hcα : ∀ x ∈ c.source, c x = extChartAt I α x) {x : M}

include hc hcs hct hcα in
/-- **Local Besov regularity of a section, read in a chart.** Let `u` be a locally integrable
section of `W` and `c` a restriction of the preferred chart at `α` to the base set of the preferred
frame of the dual-density bundle. At a point `x` of the source of `c`, the distributional section
of `u` is `B^s_{p,q}` near `x` exactly when every real component `y ↦ ℓ (u read at y)` of the
reading of `u` at `α` is `B^s_{p,q}` near `c x`. -/
theorem isLocallyMemBesovAt_ofSection_iff {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hu : LocallyIntegrableSection I G u) (hx : x ∈ c.source) :
    IsLocallyMemBesovAt φ s p q (ofSection I G u) x ↔ ∀ ℓ : G →L[ℝ] ℝ,
      (Distribution.ofFun ⟨c.target, c.open_target⟩
        (fun y ↦ (ℓ (FirstJetBundle.localRep I G u α y) : ℂ)) volume ⊤).IsLocallyMemBesovAt
          φ s p q (c x) := by
  rw [isLocallyMemBesovAt_iff _ hc hcs hct hx]
  simp only [chartComponent_ofSection c hc hct hcα hu,
    Distribution.isLocallyMemBesovAt_ofFun_iff_volume]

include hc hcs hct hcα in
/-- **Local Hölder–Zygmund regularity of a continuous section, read in a chart.** Let `u` be a
continuous section of `W`, `c` a restriction of the preferred chart at `α` to the base set of the
preferred frame of the dual-density bundle, and `0 < α' < 1`. At a point `x` of the source of `c`,
the distributional section of `u` is `B^{k+α'}_{∞,∞}` near `x`, that is locally in the
Hölder–Zygmund space `𝒞^{k+α'}`, exactly when the reading of `u` at `α` is `C^k` on a
neighbourhood of `c x` on which its `k`-th derivative is `α'`-Hölder. -/
theorem isLocallyMemBesovAt_ofSection_iff_contDiffOn {k : ℕ} {α' : ℝ≥0} (hα0 : 0 < α')
    (hα1 : α' < 1) (hu : Continuous fun x ↦ TotalSpace.mk' G x (u x)) (hx : x ∈ c.source) :
    IsLocallyMemBesovAt φ (k + α') ∞ ∞ (ofSection I G u) x ↔
      ∃ N ∈ 𝓝 (c x), ContDiffOn ℝ k (FirstJetBundle.localRep I G u α) N ∧
        ∃ L : ℝ≥0, HolderOnWith L α' (iteratedFDeriv ℝ k (FirstJetBundle.localRep I G u α)) N := by
  have ht := c.toPartialEquiv.target_subset_inter_preimage_baseSet
    (hct.trans (baseSet_trivializationAt_dualDensity _).le) hcα
  rw [isLocallyMemBesovAt_ofSection_iff hc hcs hct hcα (hu.locallyIntegrableSection I) hx]
  simp only [Distribution.isLocallyMemBesovAt_iff_isLocallyCkHolderAt φ hα0 hα1]
  exact Distribution.forall_isLocallyCkHolderAt_ofFun_iff
    ((((hu.locallyIntegrableSection I).locallyIntegrableOn α).mono_set ht).of_isAddHaarMeasure
      volume) (c.open_target.mem_nhds (c.map_source hx))
    ((hu.continuousOn_localRep I α).mono ht)
    (c.map_source hx) hα1.le

include hc hcs hct hcα in
/-- **Local little Besov regularity of a section, read in a chart.** Let `u` be a locally
integrable section of `W` and `c` a restriction of the preferred chart at `α` to the base set of
the preferred frame of the dual-density bundle. At a point `x` of the source of `c`, the
distributional section of `u` is `b^s_{p,∞}` near `x` exactly when every real component
`y ↦ ℓ (u read at y)` of the reading of `u` at `α` is `b^s_{p,∞}` near `c x`. -/
theorem isLocallyMemLittleBesovAt_ofSection_iff {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hu : LocallyIntegrableSection I G u) (hx : x ∈ c.source) :
    IsLocallyMemLittleBesovAt φ s p (ofSection I G u) x ↔ ∀ ℓ : G →L[ℝ] ℝ,
      (Distribution.ofFun ⟨c.target, c.open_target⟩
        (fun y ↦ (ℓ (FirstJetBundle.localRep I G u α y) : ℂ)) volume ⊤).IsLocallyMemLittleBesovAt
          φ s p (c x) := by
  rw [isLocallyMemLittleBesovAt_iff _ hc hcs hct hx]
  simp only [chartComponent_ofSection c hc hct hcα hu,
    Distribution.isLocallyMemLittleBesovAt_ofFun_iff_volume]

include hc hcs hct hcα in
/-- **Local little Hölder–Zygmund regularity of a continuous section, read in a chart.** Let `u`
be a continuous section of `W`, `c` a restriction of the preferred chart at `α` to the base set of
the preferred frame of the dual-density bundle, and `0 < α' < 1`. At a point `x` of the source of
`c`, the distributional section of `u` is `b^{k+α'}_{∞,∞}` near `x`, that is locally in the little
Hölder–Zygmund space `c^{k+α'}`, exactly when the reading of `u` at `α` is `C^k` on a
neighbourhood of `c x` on which its `k`-th derivative has `α'`-Hölder quotients tending to zero
at small scales. -/
theorem isLocallyMemLittleBesovAt_ofSection_iff_contDiffOn {k : ℕ} {α' : ℝ≥0} (hα0 : 0 < α')
    (hα1 : α' < 1) (hu : Continuous fun x ↦ TotalSpace.mk' G x (u x)) (hx : x ∈ c.source) :
    IsLocallyMemLittleBesovAt φ (k + α') ∞ (ofSection I G u) x ↔
      ∃ N ∈ 𝓝 (c x), ContDiffOn ℝ k (FirstJetBundle.localRep I G u α) N ∧
        MemLittleHolder α'
          (N.domRestrict (iteratedFDeriv ℝ k (FirstJetBundle.localRep I G u α))) := by
  have ht := c.toPartialEquiv.target_subset_inter_preimage_baseSet
    (hct.trans (baseSet_trivializationAt_dualDensity _).le) hcα
  rw [isLocallyMemLittleBesovAt_ofSection_iff hc hcs hct hcα (hu.locallyIntegrableSection I) hx]
  exact Distribution.forall_isLocallyMemLittleBesovAt_ofFun_iff φ hα0 hα1
    ((((hu.locallyIntegrableSection I).locallyIntegrableOn α).mono_set ht).of_isAddHaarMeasure
      volume) (c.open_target.mem_nhds (c.map_source hx))
    ((hu.continuousOn_localRep I α).mono ht)
    (c.map_source hx)

end TauCeti.BundleDistribution
