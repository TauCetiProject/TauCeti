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
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Analysis.Normed.Operator.FiniteDimensional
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

Conversely, joint convergence in the tangent bundle passes derivatives to the limit. If maps `f_i`
of a manifold without boundary converge pointwise to `g`, and the tangent maps of the `f_i`
converge jointly in `i` and the tangent vector, at every vector `v` over `x`, to `L v` for a
continuous linear map `L`, then `g` is differentiable at `x` with derivative `L`
(`TauCeti.hasMFDerivAt_of_tendsto_tangentMap`). This is the manifold form of Mathlib's
`hasFDerivAt_of_tendstoUniformlyOnFilter`, with no chart in the statement.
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

/-- The inverse of the chart at `x` sends the constant vector field `v` on the model space to
vectors converging to `v` at `x`. -/
private theorem tendsto_tangentMap_extChartAt_symm (v : E) :
    Tendsto (fun y : E ↦ tangentMap 𝓘(𝕜, E) I (extChartAt I x).symm ⟨y, v⟩)
      (𝓝 (extChartAt I x x)) (𝓝 ⟨x, v⟩) := by
  set φ := extChartAt I x
  have hφ : ContMDiffAt 𝓘(𝕜, E) I 1 φ.symm (φ x) :=
    (contMDiffOn_extChartAt_symm x).contMDiffAt (extChartAt_target_mem_nhds x)
  have h1 : tangentMap 𝓘(𝕜, E) I φ.symm ⟨φ x, v⟩ = ⟨x, v⟩ := by
    have hd : mfderiv 𝓘(𝕜, E) I φ.symm (φ x) = ContinuousLinearMap.id 𝕜 E := by
      rw [← mfderivWithin_univ, ← I.range_eq_univ]
      exact mfderivWithin_range_extChartAt_symm
    have h2 : ∀ y, y = x → (⟨y, v⟩ : TangentBundle I M) = ⟨x, v⟩ := by rintro _ rfl; rfl
    exact (congrArg (TotalSpace.mk (φ.symm (φ x))) (congrArg (fun D ↦ D v) hd)).trans
      (h2 _ (extChartAt_to_inv x))
  have h2 : ContinuousAt (fun y : E ↦ (⟨y, v⟩ : TangentBundle 𝓘(𝕜, E) E)) (φ x) :=
    ((tangentBundleModelSpaceHomeomorph 𝓘(𝕜, E)).symm.continuous.comp
      (continuous_id.prodMk continuous_const)).continuousAt
  have h3 := hφ.continuousAt_tangentMap le_rfl (x₀ := ⟨φ x, v⟩)
  exact h1 ▸ ContinuousAt.comp (f := fun y : E ↦ (⟨y, v⟩ : TangentBundle 𝓘(𝕜, E) E)) h3 h2

/-- In the charts at `x` and `g x`, joint convergence of the tangent maps of the `f i` at the vector
`v` is joint convergence of the derivatives of their coordinate expressions, applied to `v`. -/
private theorem tendsto_fderiv_extChartAt_of_tendsto_tangentMap
    (hf : ∀ᶠ p : ι × M in l ×ˢ 𝓝 x, MDifferentiableAt I I' (f p.1) p.2)
    (v : E) (hL : Tendsto (fun p : ι × TangentBundle I M ↦ tangentMap I I' (f p.1) p.2)
      (l ×ˢ 𝓝 ⟨x, v⟩) (𝓝 ⟨g x, L v⟩)) :
    (∀ᶠ p : ι × E in l ×ˢ 𝓝 (extChartAt I x x), DifferentiableAt 𝕜
      (extChartAt I' (g x) ∘ f p.1 ∘ (extChartAt I x).symm) p.2) ∧
    Tendsto (fun p : ι × E ↦ fderiv 𝕜 (extChartAt I' (g x) ∘ f p.1 ∘ (extChartAt I x).symm) p.2 v)
      (l ×ˢ 𝓝 (extChartAt I x x)) (𝓝 (L v)) := by
  set φ := extChartAt I x
  set ψ := extChartAt I' (g x)
  have hφ : ContMDiffAt 𝓘(𝕜, E) I 1 φ.symm (φ x) :=
    (contMDiffOn_extChartAt_symm x).contMDiffAt (extChartAt_target_mem_nhds x)
  have hψ : ContMDiffAt I' 𝓘(𝕜, E') 1 ψ (g x) := contMDiffAt_extChartAt
  have hT : Tendsto (fun p : ι × E ↦ tangentMap I I' (f p.1) (tangentMap 𝓘(𝕜, E) I φ.symm ⟨p.2, v⟩))
      (l ×ˢ 𝓝 (φ x)) (𝓝 ⟨g x, L v⟩) :=
    hL.comp (tendsto_fst.prodMk ((tendsto_tangentMap_extChartAt_symm v).comp tendsto_snd))
  have hψT : Tendsto (fun p : ι × E ↦ tangentMap I' 𝓘(𝕜, E') ψ
      (tangentMap I I' (f p.1) (tangentMap 𝓘(𝕜, E) I φ.symm ⟨p.2, v⟩)))
      (l ×ˢ 𝓝 (φ x)) (𝓝 ⟨ψ (g x), L v⟩) := by
    have h := (hψ.continuousAt_tangentMap le_rfl (x₀ := ⟨g x, L v⟩)).tendsto.comp hT
    have h1 : tangentMap I' 𝓘(𝕜, E') ψ ⟨g x, L v⟩ = ⟨ψ (g x), L v⟩ :=
      congrArg (TotalSpace.mk (ψ (g x)))
        (congrArg (fun D : E' →L[𝕜] E' ↦ D (L v)) (mfderiv_extChartAt_self (I := I') (x := g x)))
    rwa [h1] at h
  have hφ' : ∀ᶠ y in 𝓝 (φ x), MDifferentiableAt 𝓘(𝕜, E) I φ.symm y := by
    filter_upwards [(isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x)] with y hy
    exact ((contMDiffOn_extChartAt_symm x).contMDiffAt
      ((isOpen_extChartAt_target x).mem_nhds hy)).mdifferentiableAt one_ne_zero
  have hf' : ∀ᶠ p : ι × E in l ×ˢ 𝓝 (φ x), MDifferentiableAt I I' (f p.1) (φ.symm p.2) := by
    have h : Tendsto φ.symm (𝓝 (φ x)) (𝓝 x) := by
      simpa [φ] using hφ.continuousAt.tendsto
    exact (tendsto_fst.prodMk (h.comp tendsto_snd)).eventually hf
  have hs : ∀ᶠ p : ι × E in l ×ˢ 𝓝 (φ x), f p.1 (φ.symm p.2) ∈ (chartAt H' (g x)).source :=
    ((FiberBundle.continuous_proj E' (TangentSpace I')).tendsto _ |>.comp hT).eventually
      ((chartAt H' (g x)).open_source.mem_nhds (mem_chart_source H' (g x)))
  have hall := (tendsto_snd.eventually hφ').and (hf'.and hs)
  refine ⟨hall.mono fun p hp ↦ ?_, ?_⟩
  · exact ((mdifferentiableAt_extChartAt hp.2.2).comp p.2 (hp.2.1.comp p.2 hp.1)).differentiableAt
  · refine ((continuous_snd.comp (tangentBundleModelSpaceHomeomorph 𝓘(𝕜, E')).continuous).tendsto
      _ |>.comp hψT).congr' (hall.mono fun p hp ↦ ?_)
    have h1 := tangentMap_comp_at (I := 𝓘(𝕜, E)) (I' := I) (I'' := I') (f := φ.symm) (g := f p.1)
      ⟨p.2, v⟩ hp.2.1 hp.1
    have h2 := tangentMap_comp_at (I := 𝓘(𝕜, E)) (I' := I') (I'' := 𝓘(𝕜, E'))
      (f := f p.1 ∘ φ.symm) (g := ψ) ⟨p.2, v⟩ (mdifferentiableAt_extChartAt hp.2.2)
      (hp.2.1.comp p.2 hp.1)
    have hd := ((mdifferentiableAt_extChartAt hp.2.2).comp p.2
      (hp.2.1.comp p.2 hp.1)).differentiableAt.hasFDerivAt.hasMFDerivAt.mfderiv
    exact (congrArg (fun q ↦ (tangentBundleModelSpaceHomeomorph 𝓘(𝕜, E') q).2)
      (h2.trans (congrArg (tangentMap I' 𝓘(𝕜, E') ψ) h1))).symm.trans
        (congrArg (fun D : E →L[𝕜] E' ↦ D v) hd)

/-- **Limits of derivatives in the tangent bundle.** Let maps `f i` between manifolds, the source
without boundary and of finite dimension, be differentiable near `x` for large `i` and converge
pointwise near `x` to a map `g` which is continuous at `x`. If the tangent maps of the `f i`
converge jointly in `i` and the tangent vector to `(g x, L v)` at every vector `v` over `x`, for a
continuous linear map `L`, then `L` is the derivative of `g` at `x`. -/
theorem hasMFDerivAt_of_tendsto_tangentMap [IsRCLikeNormedField 𝕜] [FiniteDimensional 𝕜 E] [NeBot l]
    (hf : ∀ᶠ p : ι × M in l ×ˢ 𝓝 x, MDifferentiableAt I I' (f p.1) p.2)
    (hg : ContinuousAt g x) (hfg : ∀ᶠ y in 𝓝 x, Tendsto (fun i ↦ f i y) l (𝓝 (g y)))
    (hL : ∀ v : TangentSpace I x, Tendsto
      (fun p : ι × TangentBundle I M ↦ tangentMap I I' (f p.1) p.2) (l ×ˢ 𝓝 ⟨x, v⟩)
      (𝓝 ⟨g x, L v⟩)) :
    HasMFDerivAt I I' g x L := by
  let _ : RCLike 𝕜 := IsRCLikeNormedField.rclike 𝕜
  have key (v : E) := tendsto_fderiv_extChartAt_of_tendsto_tangentMap hf v (hL v)
  refine ⟨hg, HasFDerivAt.hasFDerivWithinAt ?_⟩
  let L₀ : E →L[𝕜] E' := L
  have hU : TendstoUniformlyOnFilter
      (fun i ↦ fderiv 𝕜 (extChartAt I' (g x) ∘ f i ∘ (extChartAt I x).symm)) (fun _ ↦ L₀) l
      (𝓝 (extChartAt I x x)) := by
    have h := ContinuousLinearMap.tendsto_pointwise_iff_tendsto_of_finiteDimensional (T₀ := L₀).1
      fun v ↦ (key v).2
    rw [Metric.tendstoUniformlyOnFilter_iff]
    simpa only [dist_comm] using Metric.tendsto_nhds.1 h
  refine hasFDerivAt_of_tendstoUniformlyOnFilter (l := l)
    (f := fun i ↦ extChartAt I' (g x) ∘ f i ∘ (extChartAt I x).symm)
    (f' := fun i ↦ fderiv 𝕜 (extChartAt I' (g x) ∘ f i ∘ (extChartAt I x).symm))
    (g' := fun _ ↦ L₀) hU ((key 0).1.mono fun p hp ↦ hp.hasFDerivAt) ?_
  have hx : Tendsto (extChartAt I x).symm (𝓝 (extChartAt I x x)) (𝓝 x) := by
    simpa using (continuousAt_extChartAt_symm x).tendsto
  have hsrc : ∀ᶠ y in 𝓝 x, g y ∈ (extChartAt I' (g x)).source :=
    hg.eventually (extChartAt_source_mem_nhds (g x))
  filter_upwards [hx.eventually (hfg.and hsrc)] with y hy
  exact ((continuousAt_extChartAt' hy.2).tendsto).comp hy.1

end Limit

end TauCeti
