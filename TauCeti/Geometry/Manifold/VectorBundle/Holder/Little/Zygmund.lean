/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Holder.Little.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.OfSection
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.LittleBesov
import TauCeti.Analysis.Holder.Little.Distribution
import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.BaseSetChart
import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.LocalRep
import TauCeti.Geometry.Manifold.VectorBundle.Holder.Little.Characterization
import TauCeti.Geometry.Manifold.VectorBundle.Holder.Zygmund
import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.OfSection.ChartComponent
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# The little Hölder–Zygmund spaces of sections are the little Hölder spaces

Let `V → M` be a smooth real vector bundle with finite-dimensional model fibre `F` over a smooth
manifold without boundary modelled on a finite-dimensional real inner product space `E`, and let
`A` be a finite bundle atlas of `V`, so that `M` is compact. Let `0 < α < 1`. A section of `V` of
class `C^{k,α}` has two kinds of *little* fractional regularity, each the closure of the smooth
objects in the corresponding full space:

* it lies in the little Hölder space `h^{k,α}(V)` (`TauCeti.HolderSection.littleHolder`), the
  closure of the smooth sections in `C^{k,α}(V)`; equivalently, the `k`-th derivatives of its chart
  readings have `α`-Hölder quotients tending to zero at small scales
  (`TauCeti.HolderSection.mem_littleHolder_iff_forall_mem_littleHolder_component`);
* its distributional section `TauCeti.BundleDistribution.ofSection` lies in the little
  Hölder–Zygmund space `c^{k+α} = b^{k+α}_{∞,∞}` with respect to a square chart partition `B` of
  the dual-density bundle `V →L |Λ|` (`TauCeti.SquareChartPartition.MemLittleBesov`): its
  localizations lie in the closure of the Schwartz functions in `𝒞^{k+α}`.

These agree (`TauCeti.HolderSection.memLittleBesov_ofSection_toSection_iff_mem_littleHolder`), and
a continuous section is `c^{k+α}` exactly when it is the section of an element of `h^{k,α}(V)`
(`TauCeti.FiniteBundleAtlas.memLittleBesov_ofSection_iff_exists_mem_littleHolder`). This is the
little counterpart of `TauCeti.FiniteBundleAtlas.memBesov_ofSection_iff_memHolderSection`, which
identifies the full spaces `𝒞^{k+α}` and `C^{k,α}(V)`. It turns statements about the little
Hölder–Zygmund scale of a compact manifold, such as the order shift `c^s → c^{s - m}` of the
transposes of pseudodifferential operators
(`TauCeti.SquareChartPartition.MemLittleBesov.sectionPseudodifferentialDualCLM`), into statements
about the little Hölder spaces of sections.

## The argument

Both sides are local. Being `c^{k+α}` with respect to `B` is being `c^{k+α}` near every point
(`TauCeti.SquareChartPartition.memLittleBesov_iff_forall_isLocallyMemLittleBesovAt`), whatever the
chart in which this is read. Read in the chart `baseSetChart` at the centre of chart `i` of `A`,
which is the chart of `A` and is defined on the closure of its domain, it says that the reading of
a continuous section `s` is `C^k` on a neighbourhood of the point on which its `k`-th derivative
is little `α`-Hölder
(`TauCeti.BundleDistribution.isLocallyMemLittleBesovAt_ofSection_iff_contDiffOn`), by the
Euclidean statement `Distribution.forall_isLocallyMemLittleBesovAt_ofFun_iff`. Near every point
of the compact closure of the chart image these small-scale bounds glue into one on the chart
image (`IsCompact.memLittleHolder_domRestrict`), which is the chart condition for `h^{k,α}(V)`.
Conversely, the chart condition is such a small-scale bound on the open chart image, a
neighbourhood of each of its points.

## References

* M. E. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI*, September 2008,
  Lecture I, (3.32)–(3.34) (the Zygmund spaces and the Hölder spaces).
* A. Lunardi, *Analytic Semigroups and Optimal Regularity in Parabolic Problems*, Birkhäuser
  (1995), Chapter 0 (little Hölder spaces as closures of smooth functions).
* H. Triebel, *Theory of Function Spaces II*, Birkhäuser, 1992, Chapter 7 (function spaces on
  manifolds, defined through localization in charts).
-/

public section

noncomputable section

open Bundle Set Filter MeasureTheory
open scoped NNReal ENNReal Manifold ContDiff Topology

universe u

/-! ### Local little Hölder–Zygmund regularity of a section, read in a chart -/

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
  rw [isLocallyMemLittleBesovAt_ofSection_iff hc hcs hct hcα (hu.locallyIntegrableSection I) hx]
  exact Distribution.forall_isLocallyMemLittleBesovAt_ofFun_iff φ hα0 hα1
    (((hu.locallyIntegrableSection I).locallyIntegrableOn_target c hct hcα).of_isAddHaarMeasure
      volume) (c.open_target.mem_nhds (c.map_source hx))
    ((hu.continuousOn_localRep I α).mono (target_subset_inter_preimage_baseSet c hct hcα))
    (c.map_source hx)

end TauCeti.BundleDistribution

/-! ### Little Hölder sections and the little Hölder–Zygmund space -/

namespace TauCeti

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [SigmaCompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]
  {A : FiniteBundleAtlas E M F V} {κ : Type*} [Fintype κ]
  (B : SquareChartPartition κ 𝓘(ℝ, E) (F →L[ℝ] ℝ)
    (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
  (φ : ContDiffBump (0 : E)) {k : ℕ} {α : ℝ≥0}

namespace HolderSection

/-- **The little Hölder–Zygmund space of sections is the little Hölder space.** For
`0 < α < 1`, an element `w` of `C^{k,α}(V)` lies in the little Hölder space `h^{k,α}(V)`, the
closure of the smooth sections, exactly when the distributional section of its section is
`b^{k+α}_{∞,∞}`, that is in the little Hölder–Zygmund space `c^{k+α}`, with respect to a square
chart partition `B` of the dual-density bundle. -/
theorem memLittleBesov_ofSection_toSection_iff_mem_littleHolder (hα0 : 0 < α) (hα1 : α < 1)
    (w : HolderSection A k α) :
    B.MemLittleBesov φ (k + α) ∞ (BundleDistribution.ofSection 𝓘(ℝ, E) F (toSection w)) ↔
      w ∈ littleHolder A k α := by
  have hs := continuous_toSection w
  -- The derivative field of order `k` of the chart-`i` component of `w` is the `k`-th derivative
  -- of the chart-`i` reading of its section, on the chart image.
  have hfield (i : Fin A.n) :
      (((w : ∀ i : Fin A.n, CkHolderSpaceOn k α (A.image i) F) i).iteratedFDeriv (Fin.last k) :
        A.image i → E [×k]→L[ℝ] F) =
        (A.image i : Set E).domRestrict (iteratedFDeriv ℝ k (A.coord i (toSection w))) := by
    ext1 y
    exact (CkHolderSpaceOn.iteratedFDeriv_eq _ (coord_toSection w i) (Fin.last k) y).symm
  rw [B.memLittleBesov_iff_forall_isLocallyMemLittleBesovAt,
    mem_littleHolder_iff_forall_mem_littleHolder_component hα1]
  refine ⟨fun h i ↦ ?_, fun hw x ↦ ?_⟩
  · rw [CkHolderSpaceOn.mem_littleHolder_iff, hfield]
    -- Near every point of the closure of the image of chart `i`, the reading has little
    -- `α`-Hölder `k`-th derivative; these small-scale bounds glue on the chart image.
    refine (A.isCompact_closure_image i).memLittleHolder_domRestrict subset_closure
      fun y hy ↦ ?_
    obtain ⟨x, hx, rfl⟩ := A.closure_image_subset_chart_image_closure_dom i hy
    set c := baseSetChart (F →L[ℝ] ℝ) 𝓘(ℝ, E)
      (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x) (A.center i)
    have hcx : c x = A.chart i x := by
      rw [coe_baseSetChart, extChartAt_model_apply_eq_chartAt_apply]
    obtain ⟨N, hN, -, hl⟩ :=
      (BundleDistribution.isLocallyMemLittleBesovAt_ofSection_iff_contDiffOn
        (contMDiffOn_baseSetChart _ _)
        (contMDiffOn_baseSetChart_symm _ _)
        (baseSetChart_source_subset _ _)
        (fun y _ ↦ by rw [coe_baseSetChart]) hα0 hα1 hs
        (A.closure_dom_subset_baseSetChart_source i hx)).1 (h x)
    rw [hcx] at hN
    rw [A.localRep_center] at hl
    exact ⟨N, hN, hl⟩
  · obtain ⟨i, hi⟩ := A.exists_mem_dom x
    set c := baseSetChart (F →L[ℝ] ℝ) 𝓘(ℝ, E)
      (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x) (A.center i)
    have hcx : c x = A.chart i x := by
      rw [coe_baseSetChart, extChartAt_model_apply_eq_chartAt_apply]
    refine (BundleDistribution.isLocallyMemLittleBesovAt_ofSection_iff_contDiffOn
      (contMDiffOn_baseSetChart _ _)
      (contMDiffOn_baseSetChart_symm _ _)
      (baseSetChart_source_subset _ _)
      (fun y _ ↦ by rw [coe_baseSetChart]) hα0 hα1 hs
      (A.dom_subset_baseSetChart_source i hi)).2 ?_
    -- The reading of `w` in chart `i` is `C^k` on the open chart image, with little
    -- `α`-Hölder `k`-th derivative there.
    rw [A.localRep_center, hcx]
    refine ⟨A.image i, (A.image i).isOpen.mem_nhds (A.mem_image.2 ⟨x, hi, rfl⟩),
      ((w : ∀ i : Fin A.n, CkHolderSpaceOn k α (A.image i) F) i).contDiffOn (coord_toSection w i),
      ?_⟩
    rw [← hfield]
    exact CkHolderSpaceOn.mem_littleHolder_iff.1 (hw i)

end HolderSection

namespace FiniteBundleAtlas

/-- **Little Hölder–Zygmund sections are little Hölder sections.** For `0 < α < 1`, the
distributional section of a continuous section `s` is `b^{k+α}_{∞,∞}`, that is in the little
Hölder–Zygmund space `c^{k+α}`, with respect to a square chart partition `B` of the dual-density
bundle exactly when `s` is the section of an element of the little Hölder space `h^{k,α}(V)` of
the finite bundle atlas `A`. -/
theorem memLittleBesov_ofSection_iff_exists_mem_littleHolder (hα0 : 0 < α) (hα1 : α < 1)
    {s : ∀ x, V x} (hs : Continuous fun x ↦ TotalSpace.mk' F x (s x)) :
    B.MemLittleBesov φ (k + α) ∞ (BundleDistribution.ofSection 𝓘(ℝ, E) F s) ↔
      ∃ w ∈ HolderSection.littleHolder A k α, HolderSection.toSection w = s := by
  refine ⟨fun h ↦ ?_, fun ⟨w, hw, hws⟩ ↦ ?_⟩
  · obtain ⟨w, hws⟩ := memHolderSection_iff_exists_toSection_eq.1
      ((memBesov_ofSection_iff_memHolderSection B φ hα0 hα1 hs).1 h.memBesov)
    rw [← hws] at h
    exact ⟨w, (HolderSection.memLittleBesov_ofSection_toSection_iff_mem_littleHolder B φ hα0 hα1
      w).1 h, hws⟩
  · rw [← hws]
    exact (HolderSection.memLittleBesov_ofSection_toSection_iff_mem_littleHolder B φ hα0 hα1 w).2 hw

end FiniteBundleAtlas

end TauCeti
