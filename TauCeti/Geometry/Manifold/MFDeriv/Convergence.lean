/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic

/-!
# Convergence of the derivatives of converging maps in the tangent bundle

Let maps `u_i` of a normed space, such as the plane `ℝ × ℝ`, into a compact manifold `M` converge to
a map `g` in `C¹` on compact sets, in the form in which compactness theorems for Floer cylinders
deliver it: locally uniformly after an injective continuous map `e : M → F` into a Hausdorff uniform
space, such as a Whitney embedding, with the derivatives of the coordinate expressions
`extChartAt I α ∘ u_i` converging locally uniformly, in every extended chart, on the set where `g`
takes values in its source. A manifold carries no uniform structure in which to state uniform
convergence of derivatives; the manifold form is joint convergence of the points with the vectors in
the tangent bundle. This file proves that the points `u_i(z)` with the vectors `du_i(z) v` converge
in the tangent bundle to `g(z₀)` with `dg(z₀) v`, jointly in `i` and `z → z₀`
(`TauCeti.tendsto_tangentBundle_mfderiv_of_tendstoLocallyUniformlyOn`), by reading them off in the
tangent coordinates of the chart at `g(z₀)`. The statement only sees a neighbourhood of `z₀`, so it
is stated for maps that are differentiable, and converge, only on an open set containing it, such as
the ends of punctured Floer domains read in end coordinates; the whole space is the case `U = univ`.
-/

public section

open Filter Function Set Topology
open scoped Manifold Uniformity

namespace TauCeti

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I 1 M]
  [CompactSpace M] [UniformSpace F] [T2Space F]

/-- **Derivatives of converging maps converge in the tangent bundle.** Let maps `u i` of a normed
space `V`, eventually differentiable on an open set `U`, converge on `U` to a map `g` that is `C¹`
on `U`, locally uniformly after an injective continuous map `e` of the compact manifold `M` into a
Hausdorff uniform space, and let their derivatives converge locally uniformly in every extended
chart, on the part of `U` where `g` takes values in its source. Then for every `z₀ ∈ U` and every
`v` the vectors `mfderiv (u i) z v` at the points `u i z` converge in the tangent bundle to
`mfderiv g z₀ v` at `g z₀`, jointly in `i` and `z → z₀`. -/
theorem tendsto_tangentBundle_mfderiv_of_tendstoLocallyUniformlyOn {V ι : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {l : Filter ι} {g : V → M} {e : M → F}
    (he : Continuous e) (he_inj : Injective e) {u : ι → V → M} {U : Set V}
    (hU : IsOpen U) (hu : ∀ᶠ i in l, MDifferentiableOn 𝓘(ℝ, V) I (u i) U)
    (hg : ContMDiffOn 𝓘(ℝ, V) I 1 g U)
    (hconv : TendstoLocallyUniformlyOn (fun i ↦ e ∘ u i) (e ∘ g) l U)
    (hd : ∀ α, TendstoLocallyUniformlyOn (fun i ↦ fderiv ℝ (extChartAt I α ∘ u i))
      (fderiv ℝ (extChartAt I α ∘ g)) l (U ∩ g ⁻¹' (extChartAt I α).source)) {z₀ : V}
    (hz₀ : z₀ ∈ U) (v : V) :
    Tendsto (fun p : ι × V ↦ (⟨u p.1 p.2, mfderiv 𝓘(ℝ, V) I (u p.1) p.2 v⟩ : TangentBundle I M))
      (l ×ˢ 𝓝 z₀) (𝓝 ⟨g z₀, mfderiv 𝓘(ℝ, V) I g z₀ v⟩) := by
  set α := g z₀
  have hz : g z₀ ∈ (extChartAt I α).source := mem_extChartAt_source α
  have hUn : U ∈ 𝓝 z₀ := hU.mem_nhds hz₀
  have hgc : ContinuousAt g z₀ := hg.continuousOn.continuousAt hUn
  have hw : Tendsto (Prod.snd : ι × V → V) (l ×ˢ 𝓝 z₀) (𝓝 z₀) := tendsto_snd
  -- Eventually the points `z` lie in `U`, where the `u i` are differentiable.
  have hev : ∀ᶠ p : ι × V in l ×ˢ 𝓝 z₀,
      MDifferentiableOn 𝓘(ℝ, V) I (u p.1) U ∧ p.2 ∈ U :=
    (tendsto_fst.eventually hu).and (hw.eventually hUn)
  -- The points converge: `e ∘ u i` converges locally uniformly on `U` to `e ∘ g`, continuous at
  -- `z₀`, and `e` is a closed embedding of the compact manifold.
  have hpt : Tendsto (fun p : ι × V ↦ u p.1 p.2) (l ×ˢ 𝓝 z₀) (𝓝 α) := by
    rw [(he.isClosedEmbedding he_inj).isInducing.tendsto_nhds_iff]
    have h1 := tendstoLocallyUniformlyOn_iff_forall_tendsto.1 hconv z₀ hz₀
    rw [nhdsWithin_eq_nhds.2 hUn] at h1
    exact (((he.continuousAt.comp hgc).tendsto).comp hw).congr_uniformity h1
  -- The coordinate derivatives converge locally uniformly near `z₀`, to a continuous limit.
  have hS : U ∩ g ⁻¹' (extChartAt I α).source ∈ 𝓝 z₀ :=
    inter_mem hUn (hgc.preimage_mem_nhds (extChartAt_source_mem_nhds' hz))
  have hdc : ContinuousAt (fderiv ℝ (extChartAt I α ∘ g)) z₀ :=
    (((contMDiffAt_iff_target_of_mem_source (by rwa [← extChartAt_source I])).1
      (hg.contMDiffAt hUn)).2.contDiffAt.fderiv_right (m := 0) (by norm_num)).continuousAt
  have h2 := tendstoLocallyUniformlyOn_iff_forall_tendsto.1 (hd α) z₀ ⟨hz₀, hz⟩
  rw [nhdsWithin_eq_nhds.2 hS] at h2
  have hfd : Tendsto (fun p : ι × V ↦ fderiv ℝ (extChartAt I α ∘ u p.1) p.2)
      (l ×ˢ 𝓝 z₀) (𝓝 (fderiv ℝ (extChartAt I α ∘ g) z₀)) :=
    (hdc.tendsto.comp hw).congr_uniformity h2
  exact tendsto_tangentBundle_mfderiv_of_tendsto_fderiv_extChartAt_comp (Q := fun p ↦ u p.1)
    (z := Prod.snd) hgc hz
    (hev.mono fun p hp ↦ ((hp.1 _ hp.2).mdifferentiableAt (hU.mem_nhds hp.2)).continuousAt) hpt
    v (((ContinuousLinearMap.apply ℝ E v).continuous.tendsto _).comp hfd)

end TauCeti
