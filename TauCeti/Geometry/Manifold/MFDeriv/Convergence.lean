/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import TauCeti.Analysis.Normed.Operator.FiniteDimensional
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.ExtChartAt
import TauCeti.Topology.VectorBundle.Trivialization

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

Conversely, joint convergence in the tangent bundle passes derivatives to the limit. Let maps `f_i`
from a finite-dimensional real or complex manifold without boundary be differentiable near `x` and
converge pointwise near `x` to a map `g` which is continuous at `x`. If the tangent maps of the
`f_i` converge jointly in `i` and the tangent vector, at every vector `v` over `x`, to `L v` for a
continuous linear map `L`, then `g` is differentiable at `x` with derivative `L`
(`TauCeti.hasMFDerivAt_of_tendsto_tangentMap`). This is the manifold form of Mathlib's
`hasFDerivAt_of_tendstoUniformlyOnFilter`, with no chart in the statement. Its proof reads the
convergence of the tangent maps at a vector `v` in the charts at `x` and `g x`, as convergence of
the derivatives of the coordinate expressions of the `f_i` applied to `v`
(`TauCeti.tendsto_fderiv_extChartAt_of_tendsto_tangentMap`).
-/

public section

open Bundle Filter Set Topology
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

section Limit

variable {𝕜 E E' H H' M M' ι : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners 𝕜 E H} {I' : ModelWithCorners 𝕜 E' H'} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']
  {l : Filter ι} {f : ι → M → M'} {g : M → M'} {x : M}
  {L : TangentSpace I x →L[𝕜] TangentSpace I' (g x)}

omit [IsManifold I' 1 M'] in
/-- Near the image of `x` in the extended chart at `x`, maps `f i` which are differentiable near `x`
for large `i` are differentiable at the inverse chart image of each point, and the inverse chart
is differentiable there. -/
private theorem eventually_mdifferentiableAt_comp_extChartAt_symm
    (hf : ∀ᶠ p : ι × M in l ×ˢ 𝓝 x, MDifferentiableAt I I' (f p.1) p.2) :
    ∀ᶠ p : ι × E in l ×ˢ 𝓝 (extChartAt I x x),
      MDifferentiableAt I I' (f p.1) ((extChartAt I x).symm p.2) ∧
        MDifferentiableAt 𝓘(𝕜, E) I (extChartAt I x).symm p.2 := by
  have hφ : ∀ᶠ y in 𝓝 (extChartAt I x x), MDifferentiableAt 𝓘(𝕜, E) I (extChartAt I x).symm y := by
    filter_upwards [(isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x)] with y hy
    exact ((contMDiffOn_extChartAt_symm x).contMDiffAt
      ((isOpen_extChartAt_target x).mem_nhds hy)).mdifferentiableAt one_ne_zero
  have hφx : Tendsto (extChartAt I x).symm (𝓝 (extChartAt I x x)) (𝓝 x) := by
    simpa using (continuousAt_extChartAt_symm (I := I) x).tendsto
  exact ((tendsto_fst.prodMk (hφx.comp tendsto_snd)).eventually hf).and
    (tendsto_snd.eventually hφ)

/-- If maps `f i`, differentiable near `x` for large `i`, converge to `g x` jointly in `i` and the
point near `x`, then their coordinate expressions in the extended charts at `x` and `g x` are
eventually differentiable near the image of `x`. -/
private theorem eventually_differentiableAt_extChartAt_comp
    (hf : ∀ᶠ p : ι × M in l ×ˢ 𝓝 x, MDifferentiableAt I I' (f p.1) p.2)
    (hpt : Tendsto (fun p : ι × M ↦ f p.1 p.2) (l ×ˢ 𝓝 x) (𝓝 (g x))) :
    ∀ᶠ p : ι × E in l ×ˢ 𝓝 (extChartAt I x x), DifferentiableAt 𝕜
      (extChartAt I' (g x) ∘ f p.1 ∘ (extChartAt I x).symm) p.2 := by
  have hφx : Tendsto (extChartAt I x).symm (𝓝 (extChartAt I x x)) (𝓝 x) := by
    simpa using (continuousAt_extChartAt_symm (I := I) x).tendsto
  have hs := (hpt.comp (tendsto_fst.prodMk (hφx.comp tendsto_snd))).eventually
    ((chartAt H' (g x)).open_source.mem_nhds (mem_chart_source H' (g x)))
  filter_upwards [eventually_mdifferentiableAt_comp_extChartAt_symm hf, hs] with p hp hps
  exact ((mdifferentiableAt_extChartAt hps).comp p.2 (hp.1.comp p.2 hp.2)).differentiableAt

/-- In the charts at `x` and `g x`, joint convergence of the tangent maps of the `f i` at the vector
`v` gives joint convergence of the derivatives of their coordinate expressions, applied to `v`. The
identifications `tangentSpaceCastModel` read `v` and `L v` in the model spaces. This is a converse
of `TauCeti.tendsto_tangentBundle_mfderiv_of_tendsto_fderiv_extChartAt_comp`. -/
theorem tendsto_fderiv_extChartAt_of_tendsto_tangentMap
    (hf : ∀ᶠ p : ι × M in l ×ˢ 𝓝 x, MDifferentiableAt I I' (f p.1) p.2)
    (v : TangentSpace I x) (hL : Tendsto (fun p : ι × TangentBundle I M ↦
      tangentMap I I' (f p.1) p.2) (l ×ˢ 𝓝 ⟨x, v⟩) (𝓝 ⟨g x, L v⟩)) :
    Tendsto (fun p : ι × E ↦ fderiv 𝕜 (extChartAt I' (g x) ∘ f p.1 ∘ (extChartAt I x).symm) p.2
        (tangentSpaceCastModel I x v))
      (l ×ˢ 𝓝 (extChartAt I x x)) (𝓝 (tangentSpaceCastModel I' (g x) (L v))) := by
  set φ := extChartAt I x
  set T := trivializationAt E' (TangentSpace I') (g x)
  have hQ := eventually_mdifferentiableAt_comp_extChartAt_symm hf
  have hT : Tendsto (fun p : ι × E ↦ (⟨(f p.1 ∘ φ.symm) p.2, mfderiv 𝓘(𝕜, E) I' (f p.1 ∘ φ.symm) p.2
      (tangentSpaceCastModel I x v)⟩ : TangentBundle I' M')) (l ×ˢ 𝓝 (φ x)) (𝓝 ⟨g x, L v⟩) := by
    refine (hL.comp (tendsto_fst.prodMk ((TangentBundle.tendsto_tangentMap_extChartAt_symm
      ⟨x, v⟩ (by simp [I.range_eq_univ])).comp tendsto_snd))).congr' ?_
    filter_upwards [hQ] with p hp
    exact (tangentMap_comp_at (I := 𝓘(𝕜, E)) (I' := I) (I'' := I') ⟨p.2, _⟩ hp.1 hp.2).symm
  have hb : g x ∈ T.baseSet := FiberBundle.mem_baseSet_trivializationAt' _
  obtain ⟨hpt, hvec⟩ := (T.tendsto_mk_nhds_mk_iff 𝕜 hb).1 hT
  have hs : ∀ᶠ p : ι × E in l ×ˢ 𝓝 (φ x), (f p.1 ∘ φ.symm) p.2 ∈ (chartAt H' (g x)).source :=
    hpt.eventually ((chartAt H' (g x)).open_source.mem_nhds (mem_chart_source H' (g x)))
  rw [Manifold.continuousLinearMapAt_trivializationAt_self] at hvec
  refine hvec.congr' ((hQ.and hs).mono fun p hp ↦ ?_)
  -- The vector `v` lies in `E`, which is by definition its own tangent space at `p.2`.
  exact congr($(TangentBundle.continuousLinearMapAt_trivializationAt hp.2) _).trans
    ((hp.1.1.comp p.2 hp.1.2).continuousAt.fderiv_extChartAt_comp_apply
      (by rw [extChartAt_source]; exact hp.2) _).symm

/-- **Limits of derivatives in the tangent bundle.** Let maps `f i` between real or complex
manifolds, the source without boundary and of finite dimension, be differentiable near `x` for large
`i` and converge pointwise near `x` to a map `g` which is continuous at `x`. If the tangent maps of
the `f i` converge jointly in `i` and the tangent vector to `(g x, L v)` at every vector `v` over
`x`, for a continuous linear map `L`, then `L` is the derivative of `g` at `x`. -/
theorem hasMFDerivAt_of_tendsto_tangentMap [IsRCLikeNormedField 𝕜] [FiniteDimensional 𝕜 E] [NeBot l]
    (hf : ∀ᶠ p : ι × M in l ×ˢ 𝓝 x, MDifferentiableAt I I' (f p.1) p.2)
    (hg : ContinuousAt g x) (hfg : ∀ᶠ y in 𝓝 x, Tendsto (fun i ↦ f i y) l (𝓝 (g y)))
    (hL : ∀ v : TangentSpace I x, Tendsto
      (fun p : ι × TangentBundle I M ↦ tangentMap I I' (f p.1) p.2) (l ×ˢ 𝓝 ⟨x, v⟩)
      (𝓝 ⟨g x, L v⟩)) :
    HasMFDerivAt I I' g x L := by
  let _ : RCLike 𝕜 := IsRCLikeNormedField.rclike 𝕜
  -- The points converge: project the convergence of the tangent maps at the zero vectors.
  have hpt : Tendsto (fun p : ι × M ↦ f p.1 p.2) (l ×ˢ 𝓝 x) (𝓝 (g x)) :=
    ((FiberBundle.continuous_proj E' (TangentSpace I')).tendsto _).comp ((hL 0).comp
      (tendsto_fst.prodMk (((Trivialization.continuous_zeroSection 𝕜 (F := E)
        (E := TangentSpace I)).tendsto x).comp tendsto_snd)))
  -- The derivative `L`, read in the model spaces.
  let L₀ : E →L[𝕜] E' :=
    tangentSpaceCastModel I' (g x) ∘L L ∘L (tangentSpaceCastModel I x).symm
  have hU : TendstoUniformlyOnFilter
      (fun i ↦ fderiv 𝕜 (extChartAt I' (g x) ∘ f i ∘ (extChartAt I x).symm)) (fun _ ↦ L₀) l
      (𝓝 (extChartAt I x x)) := by
    have h := ContinuousLinearMap.tendsto_pointwise_iff_tendsto_of_finiteDimensional (T₀ := L₀).1
      fun v ↦ by
        simpa [L₀] using tendsto_fderiv_extChartAt_of_tendsto_tangentMap hf _
          (hL ((tangentSpaceCastModel I x).symm v))
    exact Metric.tendstoUniformlyOnFilter_iff.2 fun ε hε ↦
      (Metric.tendsto_nhds.1 h ε hε).mono fun p hp ↦ by rwa [dist_comm]
  have hx : Tendsto (extChartAt I x).symm (𝓝 (extChartAt I x x)) (𝓝 x) := by
    simpa using (continuousAt_extChartAt_symm x).tendsto
  have hsrc : ∀ᶠ y in 𝓝 x, g y ∈ (extChartAt I' (g x)).source :=
    hg.eventually (extChartAt_source_mem_nhds (g x))
  have hd : HasFDerivAt (writtenInExtChartAt I I' x g) L₀ (extChartAt I x x) := by
    refine hasFDerivAt_of_tendstoUniformlyOnFilter (l := l)
      (f := fun i ↦ extChartAt I' (g x) ∘ f i ∘ (extChartAt I x).symm)
      (f' := fun i ↦ fderiv 𝕜 (extChartAt I' (g x) ∘ f i ∘ (extChartAt I x).symm))
      (g' := fun _ ↦ L₀) hU
      ((eventually_differentiableAt_extChartAt_comp hf hpt).mono fun p hp ↦ hp.hasFDerivAt) ?_
    filter_upwards [hx.eventually (hfg.and hsrc)] with y hy
    exact ((continuousAt_extChartAt' hy.2).tendsto).comp hy.1
  exact ⟨hg, hd.hasFDerivWithinAt⟩

end Limit

end TauCeti
