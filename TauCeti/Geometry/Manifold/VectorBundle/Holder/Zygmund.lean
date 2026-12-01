/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Holder.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.OfSection
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Besov
import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.BaseSetChart
import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.LocalRep
import TauCeti.Geometry.Manifold.VectorBundle.Holder.Atlas
import TauCeti.Geometry.Manifold.VectorBundle.Section.LocalBesov.OfSection
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# The Hölder–Zygmund spaces of sections are the Hölder spaces

Let `V → M` be a smooth real vector bundle with finite-dimensional model fibre `F` over a smooth
manifold without boundary modelled on a finite-dimensional real inner product space `E`, and let
`A` be a finite bundle atlas of `V`, so that `M` is compact. A section `s` of `V` has two kinds of
fractional regularity:

* it lies in the Hölder space `C^{k,α}(V)` when its readings in the charts of `A` are `C^{k,α}`
  (`TauCeti.FiniteBundleAtlas.MemHolderSection`): `C^k` on the chart images with bounded
  derivatives and `α`-Hölder `k`-th derivative;
* its distributional section `TauCeti.BundleDistribution.ofSection` lies in the Hölder–Zygmund
  space `𝒞^{k+α} = B^{k+α}_{∞,∞}` with respect to a square chart partition `B` of the dual-density
  bundle `V →L |Λ|` (`TauCeti.SquareChartPartition.MemBesov`), defined from the dyadic
  Littlewood–Paley blocks of its localizations.

For `0 < α < 1` and a continuous section these agree
(`TauCeti.FiniteBundleAtlas.memBesov_ofSection_iff_memHolderSection`). This is the bundle form of
the identification `𝒞^{k+α} = C^{k,α}` of the Euclidean Zygmund spaces
(`TauCeti.BesovSpace.ckHolderSpaceEquiv`), which turns mapping and regularity theorems on the
Hölder–Zygmund scale of a compact manifold into Schauder statements for sections. The inclusion
`C^{k,α}(V) ⊆ 𝒞^{k+α}` holds for every `α ≤ 1`
(`TauCeti.FiniteBundleAtlas.MemHolderSection.memBesov_ofSection`).

Continuity is what makes the converse a statement about `s` itself: the Zygmund regularity of
`ofSection s` sees `s` only almost everywhere, and a section in `C^{k,α}(V)` is continuous
(`TauCeti.FiniteBundleAtlas.MemHolderSection.continuous`).

## The argument

Both sides are local. Being `𝒞^{k+α}` with respect to `B` is being `𝒞^{k+α}` near every point
(`TauCeti.SquareChartPartition.memBesov_iff_forall_isLocallyMemBesovAt`), whatever the chart in
which this is read. Read in the chart `baseSetChart` at the centre of chart `i` of `A`, which is
the chart of `A` and is defined on the closure of its domain
(`TauCeti.FiniteBundleAtlas.closure_dom_subset_baseSetChart_source`), it says that the reading
`A.coord i s` is `C^k` near the point with `α`-Hölder `k`-th derivative
(`TauCeti.BundleDistribution.isLocallyMemBesovAt_ofSection_iff_contDiffOn`). Near every point
of the compact closure of the chart image these local bounds glue into the `C^{k,α}` bound on the
chart image (`TauCeti.FiniteBundleAtlas.exists_eq_coord_of_forall_mem_closure`). Conversely, a
`C^{k,α}` reading on the open chart image is such a local bound at each of its points.

## References

* M. E. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI*, September 2008,
  Lecture I, (3.32)–(3.34) (the Zygmund spaces and the Hölder spaces).
* H. Triebel, *Theory of Function Spaces II*, Birkhäuser, 1992, Chapter 7 (function spaces on
  manifolds, defined through localization in charts).
-/

public section

noncomputable section

open Bundle Set Filter
open scoped NNReal ENNReal Manifold ContDiff Topology

universe u

namespace TauCeti.FiniteBundleAtlas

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
  (φ : ContDiffBump (0 : E)) {k : ℕ} {α : ℝ≥0} {s : ∀ x, V x}

/-- **Hölder sections are Hölder–Zygmund.** For `α ≤ 1`, the distributional section of a section
with `C^{k,α}` readings in the charts of `A` is `B^{k+α}_{∞,∞}`, that is in the Hölder–Zygmund
space `𝒞^{k+α}`, with respect to every square chart partition `B` of the dual-density bundle. -/
theorem MemHolderSection.memBesov_ofSection (hα : α ≤ 1) (h : A.MemHolderSection k α s) :
    B.MemBesov φ (k + α) ∞ ∞ (BundleDistribution.ofSection 𝓘(ℝ, E) F s) := by
  have hs := h.continuous
  rw [B.memBesov_iff_forall_isLocallyMemBesovAt]
  intro x
  obtain ⟨i, hi⟩ := A.exists_mem_dom x
  obtain ⟨f, hf⟩ := memHolderSection_iff.1 h i
  set c := baseSetChart (F →L[ℝ] ℝ) 𝓘(ℝ, E) (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x)
    (A.center i)
  have hcα : ∀ y ∈ c.source, c y = extChartAt 𝓘(ℝ, E) (A.center i) y := fun y _ ↦ by
    rw [coe_baseSetChart]
  have hx : x ∈ c.source := A.dom_subset_baseSetChart_source i hi
  have hcx : c x = A.chart i x := by
    rw [coe_baseSetChart, extChartAt_model_apply_eq_chartAt_apply]
  rw [BundleDistribution.isLocallyMemBesovAt_ofSection_iff (contMDiffOn_baseSetChart _ _)
    (contMDiffOn_baseSetChart_symm _ _) (baseSetChart_source_subset _ _) hcα
    (hs.locallyIntegrableSection _) hx]
  intro ℓ
  refine (Distribution.IsLocallyCkHolderAt.isLocallyMemBesovAt φ ?_)
  -- The reading `A.coord i s` is `C^{k,α}` on the open chart image, a neighbourhood of `c x`.
  refine (Distribution.forall_isLocallyCkHolderAt_ofFun_iff
    (((hs.locallyIntegrableSection _).locallyIntegrableOn_target c (baseSetChart_source_subset _ _)
      hcα).of_isAddHaarMeasure _) (c.open_target.mem_nhds (c.map_source hx))
    ((hs.continuousOn_localRep _ _).mono (target_subset_inter_preimage_baseSet c
      (baseSetChart_source_subset _ _) hcα)) (c.map_source hx) hα).2 ?_ ℓ
  rw [A.localRep_center, hcx]
  exact ⟨A.image i, (A.image i).isOpen.mem_nhds (A.mem_image.2 ⟨x, hi, rfl⟩),
    f.contDiffOn fun y ↦ (hf y).symm, _, f.holderOnWith_iteratedFDeriv fun y ↦ (hf y).symm⟩

/-- **The Hölder–Zygmund space of sections is the Hölder space.** For `0 < α < 1`, the
distributional section of a continuous section `s` is `B^{k+α}_{∞,∞}`, that is in the
Hölder–Zygmund space `𝒞^{k+α}`, with respect to a square chart partition `B` of the dual-density
bundle exactly when the readings of `s` in the charts of the finite bundle atlas `A` are
`C^{k,α}`. -/
theorem memBesov_ofSection_iff_memHolderSection (hα0 : 0 < α) (hα1 : α < 1)
    (hs : Continuous fun x ↦ TotalSpace.mk' F x (s x)) :
    B.MemBesov φ (k + α) ∞ ∞ (BundleDistribution.ofSection 𝓘(ℝ, E) F s) ↔
      A.MemHolderSection k α s := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.memBesov_ofSection B φ hα1.le⟩
  rw [B.memBesov_iff_forall_isLocallyMemBesovAt] at h
  -- Near every point of the closure of the image of chart `i`, the reading is `C^k` with
  -- `α`-Hölder `k`-th derivative; these local bounds glue on the chart image.
  refine memHolderSection_iff.2 fun i ↦ exists_eq_coord_of_forall_mem_closure (B := A) i
    fun y hy ↦ ?_
  obtain ⟨x, hx, rfl⟩ := A.closure_image_subset_chart_image_closure_dom i hy
  set c := baseSetChart (F →L[ℝ] ℝ) 𝓘(ℝ, E) (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x)
    (A.center i)
  have hcx : c x = A.chart i x := by
    rw [coe_baseSetChart, extChartAt_model_apply_eq_chartAt_apply]
  obtain ⟨N, hN, hcd, L, hL⟩ :=
    (BundleDistribution.isLocallyMemBesovAt_ofSection_iff_contDiffOn
      (contMDiffOn_baseSetChart _ _) (contMDiffOn_baseSetChart_symm _ _)
      (baseSetChart_source_subset _ _) (fun y _ ↦ by rw [coe_baseSetChart]) hα0 hα1 hs
      (A.closure_dom_subset_baseSetChart_source i hx)).1 (h x)
  rw [hcx] at hN
  rw [A.localRep_center] at hcd hL
  obtain ⟨r, hr, hrN⟩ := Metric.mem_nhds_iff.1 hN
  exact ⟨Metric.ball _ r, Metric.isOpen_ball, Metric.mem_ball_self hr, hcd.mono hrN, r, hr, L,
    hL.mono hrN⟩

end TauCeti.FiniteBundleAtlas
