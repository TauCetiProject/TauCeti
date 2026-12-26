/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.MFDeriv.Curve
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic

/-!
# Convergence of the derivatives of converging maps in the tangent bundle

Let maps `u_k` of a normed space, such as the plane `ℝ × ℝ`, into a compact manifold `M` converge to
a map `g` in `C¹` on compact sets, in the form in which compactness theorems for Floer cylinders
deliver it: locally uniformly after an injective continuous map `e : M → F` into a Hausdorff uniform
space, such as a Whitney embedding, with the derivatives of the coordinate expressions
`extChartAt I α ∘ u_k` converging locally uniformly, in every extended chart, on the set where `g`
takes values in its source. A manifold carries no uniform structure in which to state uniform
convergence of velocities; the manifold form of uniform `C¹` convergence of curves is joint
convergence of the points with the velocities in the tangent bundle, the form in which line
integrals and the actions of loops converge (`TauCeti.IsSmoothForm.tendsto_pathIntegral`). This file
proves that the points `u_k(z)` with the vectors `du_k(z) v` converge in the tangent bundle to
`g(z₀)` with `dg(z₀) v`, jointly as `k → ∞` and `z → z₀`
(`TauCeti.tendsto_tangentBundle_mfderiv_of_tendstoLocallyUniformlyOn`), and that for maps of the
plane the loops `τ ↦ u_k(s₀, τ)` converge to `τ ↦ g(s₀, τ)` in that sense
(`TauCeti.tendsto_tangentBundle_curveVelocity_of_tendstoLocallyUniformlyOn`), since the velocity of
a loop is the derivative of the cylinder along `(0, 1)`. The first statement is read off in the
tangent coordinates of the chart at `g(z₀)`. It only sees a neighbourhood of `z₀`, so it is stated
for maps that are differentiable, and converge, only on an open set containing it, such as the ends
of punctured Floer domains read in end coordinates; the whole plane is the case `U = univ`.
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

/-- **Loops of converging cylinders converge in `C¹`, locally.** Let maps `u_k` of the plane
`ℝ × ℝ`, eventually differentiable on an open set `U`, converge on `U` to a map `g` that is `C¹` on
`U`, locally uniformly after an injective continuous map `e` of the compact manifold `M` into a
Hausdorff uniform space, and let their derivatives converge locally uniformly in every extended
chart, on the part of `U` where `g` takes values in its source. Then for every `(s₀, t₀) ∈ U` the
points `u_k(s₀, t)` with the velocities of the loops `τ ↦ u_k(s₀, τ)` converge in the tangent bundle
to `g(s₀, t₀)` with the velocity of `τ ↦ g(s₀, τ)`, jointly as `k → ∞` and `t → t₀`. This is the
form in which the ends of punctured Floer domains, smooth only on a half-cylinder, and their
limits converge. -/
theorem tendsto_tangentBundle_curveVelocity_of_tendstoLocallyUniformlyOn {g : ℝ × ℝ → M} {e : M → F}
    (he : Continuous e) (he_inj : Injective e) {u : ℕ → ℝ × ℝ → M} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hu : ∀ᶠ k in atTop, MDifferentiableOn 𝓘(ℝ, ℝ × ℝ) I (u k) U)
    (hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 g U)
    (hconv : TendstoLocallyUniformlyOn (fun k ↦ e ∘ u k) (e ∘ g) atTop U)
    (hd : ∀ α, TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (extChartAt I α ∘ u k))
      (fderiv ℝ (extChartAt I α ∘ g)) atTop (U ∩ g ⁻¹' (extChartAt I α).source)) {s₀ t₀ : ℝ}
    (hs₀ : (s₀, t₀) ∈ U) :
    Tendsto (fun p : ℕ × ℝ ↦ (⟨u p.1 (s₀, p.2),
        Manifold.curveVelocity I (fun τ ↦ u p.1 (s₀, τ)) p.2⟩ : TangentBundle I M))
      (atTop ×ˢ 𝓝 t₀) (𝓝 ⟨g (s₀, t₀), Manifold.curveVelocity I (fun τ ↦ g (s₀, τ)) t₀⟩) := by
  have hw : Tendsto (fun p : ℕ × ℝ ↦ (p.1, (s₀, p.2))) (atTop ×ˢ 𝓝 t₀) (atTop ×ˢ 𝓝 (s₀, t₀)) :=
    tendsto_fst.prodMk (tendsto_const_nhds.prodMk_nhds tendsto_snd)
  -- The velocity of a loop is the derivative of the cylinder along `(0, 1)`.
  have hcv {P : ℝ × ℝ → M} {s t : ℝ} (hP : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I P (s, t)) :
      Manifold.curveVelocity I (fun τ ↦ P (s, τ)) t = mfderiv 𝓘(ℝ, ℝ × ℝ) I P (s, t) (0, 1) :=
    Manifold.curveVelocity_eq_mfderiv_snd (f := fun a b ↦ P (a, b)) hP
  rw [hcv ((hg.contMDiffAt (hU.mem_nhds hs₀)).mdifferentiableAt one_ne_zero)]
  refine ((tendsto_tangentBundle_mfderiv_of_tendstoLocallyUniformlyOn he he_inj hU hu hg hconv hd
    hs₀ (0, 1)).comp hw).congr' ?_
  filter_upwards [tendsto_fst.eventually hu,
    (tendsto_snd.comp hw).eventually (hU.mem_nhds hs₀)] with p hp hpU
  simp only [comp_apply, hcv ((hp _ hpU).mdifferentiableAt (hU.mem_nhds hpU))]

end TauCeti
