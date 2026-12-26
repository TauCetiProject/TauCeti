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

Let maps `u_i` of a normed space, such as the plane `ℝ × ℝ`, into a manifold `M` converge to a map
`g` in `C¹` on compact sets, in the form in which compactness theorems for Floer cylinders deliver
it: locally uniformly after a map `e : M → F` into a uniform space that induces the topology of `M`,
such as a Whitney embedding, with the derivatives of the coordinate expressions
`extChartAt I α ∘ u_i` converging locally uniformly on the set where `g` takes values in the source
of the extended chart. A manifold carries no uniform structure in which to state uniform
convergence of derivatives; the manifold form is joint convergence of the points with the vectors in
the tangent bundle. This file proves that the points `u_i(z)` with the vectors `du_i(z) v` converge
in the tangent bundle to `g(z₀)` with `dg(z₀) v`, jointly in `i` and `z → z₀`
(`TauCeti.tendsto_tangentBundle_mfderiv_of_tendstoLocallyUniformlyOn`), by reading them off in the
tangent coordinates of the chart at `g(z₀)`, the only chart in which the coordinate derivatives need
to converge. The statement only sees a neighbourhood of `z₀`, so it is stated for maps that are
differentiable, and converge, only on an open set containing it, such as the ends of punctured Floer
domains read in end coordinates; the whole space is the case `U = univ`.
-/

public section

open Filter Set Topology
open scoped Manifold Uniformity

namespace TauCeti

variable {𝕜 E G M F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace G] {I : ModelWithCorners 𝕜 E G} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I 1 M] [UniformSpace F]

/-- **Derivatives of converging maps converge in the tangent bundle.** Let maps `u i` of a normed
space `V`, eventually differentiable on an open set `U`, converge on `U` to a map `g` that is `C¹`
on `U`, locally uniformly after a map `e` of the manifold `M` into a uniform space that induces the
topology of `M`. Let `z₀ ∈ U`, and let the derivatives of the `u i` converge locally uniformly in
the extended chart at `g z₀`, on the part of `U` where `g` takes values in its source. Then for
every `v` the vectors `mfderiv (u i) z v` at the points `u i z` converge in the tangent bundle to
`mfderiv g z₀ v` at `g z₀`, jointly in `i` and `z → z₀`. For a compact manifold `M`, every injective
continuous map `e` into a Hausdorff uniform space induces its topology. -/
theorem tendsto_tangentBundle_mfderiv_of_tendstoLocallyUniformlyOn {V ι : Type*}
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] {l : Filter ι} {g : V → M} {e : M → F}
    (he : IsInducing e) {u : ι → V → M} {U : Set V} (hU : IsOpen U)
    (hu : ∀ᶠ i in l, MDifferentiableOn 𝓘(𝕜, V) I (u i) U)
    (hg : ContMDiffOn 𝓘(𝕜, V) I 1 g U)
    (hconv : TendstoLocallyUniformlyOn (fun i ↦ e ∘ u i) (e ∘ g) l U)
    {z₀ : V} (hz₀ : z₀ ∈ U)
    (hd : TendstoLocallyUniformlyOn (fun i ↦ fderiv 𝕜 (extChartAt I (g z₀) ∘ u i))
      (fderiv 𝕜 (extChartAt I (g z₀) ∘ g)) l (U ∩ g ⁻¹' (extChartAt I (g z₀)).source)) (v : V) :
    Tendsto (fun p : ι × V ↦ (⟨u p.1 p.2, mfderiv 𝓘(𝕜, V) I (u p.1) p.2 v⟩ : TangentBundle I M))
      (l ×ˢ 𝓝 z₀) (𝓝 ⟨g z₀, mfderiv 𝓘(𝕜, V) I g z₀ v⟩) := by
  set α := g z₀
  have hz : g z₀ ∈ (extChartAt I α).source := mem_extChartAt_source α
  have hUn : U ∈ 𝓝 z₀ := hU.mem_nhds hz₀
  have hgc : ContinuousAt g z₀ := hg.continuousOn.continuousAt hUn
  have hw : Tendsto (Prod.snd : ι × V → V) (l ×ˢ 𝓝 z₀) (𝓝 z₀) := tendsto_snd
  -- Eventually the points `z` lie in `U`, where the `u i` are differentiable.
  have hev : ∀ᶠ p : ι × V in l ×ˢ 𝓝 z₀,
      MDifferentiableOn 𝓘(𝕜, V) I (u p.1) U ∧ p.2 ∈ U :=
    (tendsto_fst.eventually hu).and (hw.eventually hUn)
  -- The points converge: `e ∘ u i` converges locally uniformly on `U` to `e ∘ g`, continuous at
  -- `z₀`, and `e` induces the topology of `M`.
  have hpt : Tendsto (fun p : ι × V ↦ u p.1 p.2) (l ×ˢ 𝓝 z₀) (𝓝 α) := by
    rw [he.tendsto_nhds_iff]
    have h1 := tendstoLocallyUniformlyOn_iff_forall_tendsto.1 hconv z₀ hz₀
    rw [nhdsWithin_eq_nhds.2 hUn] at h1
    exact (((he.continuous.continuousAt.comp hgc).tendsto).comp hw).congr_uniformity h1
  -- The coordinate derivatives converge locally uniformly near `z₀`, to a continuous limit.
  have hS : U ∩ g ⁻¹' (extChartAt I α).source ∈ 𝓝 z₀ :=
    inter_mem hUn (hgc.preimage_mem_nhds (extChartAt_source_mem_nhds' hz))
  have hdc : ContinuousAt (fderiv 𝕜 (extChartAt I α ∘ g)) z₀ :=
    (((contMDiffAt_iff_target_of_mem_source (by rwa [← extChartAt_source I])).1
      (hg.contMDiffAt hUn)).2.contDiffAt.fderiv_right (m := 0) (by norm_num)).continuousAt
  have h2 := tendstoLocallyUniformlyOn_iff_forall_tendsto.1 hd z₀ ⟨hz₀, hz⟩
  rw [nhdsWithin_eq_nhds.2 hS] at h2
  have hfd : Tendsto (fun p : ι × V ↦ fderiv 𝕜 (extChartAt I α ∘ u p.1) p.2)
      (l ×ˢ 𝓝 z₀) (𝓝 (fderiv 𝕜 (extChartAt I α ∘ g) z₀)) :=
    (hdc.tendsto.comp hw).congr_uniformity h2
  exact tendsto_tangentBundle_mfderiv_of_tendsto_fderiv_extChartAt_comp (Q := fun p ↦ u p.1)
    (z := Prod.snd) hgc hz
    (hev.mono fun p hp ↦ ((hp.1 _ hp.2).mdifferentiableAt (hU.mem_nhds hp.2)).continuousAt) hpt
    v (((ContinuousLinearMap.apply 𝕜 E v).continuous.tendsto _).comp hfd)

end TauCeti
