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
# Convergence of the loops of converging cylinders in the tangent bundle

Let maps `u_k` of the plane `ℝ × ℝ` into a compact manifold `M` converge to a map `g` in `C¹` on
compact sets, in the form in which compactness theorems for Floer cylinders deliver it: locally
uniformly after an injective continuous map `e : M → F` into a Hausdorff uniform space, such as a
Whitney embedding, with the derivatives of the coordinate expressions `extChartAt I α ∘ u_k`
converging locally uniformly, in every extended chart, on the set where `g` takes values in its
source. A manifold carries no uniform structure in which to state uniform convergence of velocities;
the manifold form of uniform `C¹` convergence of curves is joint convergence of the points with the
velocities in the tangent bundle, the form in which line integrals and the actions of loops converge
(`TauCeti.IsSmoothForm.tendsto_pathIntegral`). This file proves that the loops
`τ ↦ u_k(s₀, τ)` converge to `τ ↦ g(s₀, τ)` in that sense
(`TauCeti.tendsto_tangentBundle_curveVelocity_of_tendstoLocallyUniformlyOn`): read in the tangent
coordinates of the chart at `g(s₀, t₀)`, the velocity of a loop is the coordinate derivative of
the cylinder along `(0, 1)`. The argument only sees a neighbourhood of the loop, so it is stated
for maps that are differentiable, and converge, only on an open set containing it, such as the ends
of punctured Floer domains read in end coordinates; the whole plane is the case `U = univ`.
-/

public section

open Filter Function Set Topology
open scoped Manifold Uniformity

namespace TauCeti

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I 1 M]
  [CompactSpace M] [UniformSpace F] [T2Space F] {g : ℝ × ℝ → M}

/-- **Loops of converging cylinders converge in `C¹`, locally.** Let maps `u_k` of the plane
`ℝ × ℝ`, eventually differentiable on an open set `U`, converge on `U` to a map `g` that is `C¹` on
`U`, locally uniformly after an injective continuous map `e` of the compact manifold `M` into a
Hausdorff uniform space, and let their derivatives converge locally uniformly in every extended
chart, on the part of `U` where `g` takes values in its source. Then for every `(s₀, t₀) ∈ U` the
points `u_k(s₀, t)` with the velocities of the loops `τ ↦ u_k(s₀, τ)` converge in the tangent bundle
to `g(s₀, t₀)` with the velocity of `τ ↦ g(s₀, τ)`, jointly as `k → ∞` and `t → t₀`. This is the
form in which the ends of punctured Floer domains, smooth only on a half-cylinder, and their
limits converge. -/
theorem tendsto_tangentBundle_curveVelocity_of_tendstoLocallyUniformlyOn {e : M → F}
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
  set α := g (s₀, t₀)
  have hz : g (s₀, t₀) ∈ (extChartAt I α).source := mem_extChartAt_source α
  have hUn : U ∈ 𝓝 (s₀, t₀) := hU.mem_nhds hs₀
  have hgc : ContinuousAt g (s₀, t₀) := (hg.continuousOn.continuousAt hUn)
  have hw : Tendsto (fun p : ℕ × ℝ ↦ (s₀, p.2)) (atTop ×ˢ 𝓝 t₀) (𝓝 (s₀, t₀)) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_snd.mono_left (le_of_eq rfl))
  have hmap : Tendsto (fun p : ℕ × ℝ ↦ (p.1, (s₀, p.2))) (atTop ×ˢ 𝓝 t₀)
      (atTop ×ˢ 𝓝 (s₀, t₀)) :=
    tendsto_fst.prodMk hw
  -- Eventually the points `(s₀, t)` lie in `U`, where the `u_k` are differentiable.
  have hev : ∀ᶠ p : ℕ × ℝ in atTop ×ˢ 𝓝 t₀,
      MDifferentiableOn 𝓘(ℝ, ℝ × ℝ) I (u p.1) U ∧ (s₀, p.2) ∈ U :=
    (tendsto_fst.eventually hu).and (hw.eventually hUn)
  -- The points converge: `e ∘ u_k` converges locally uniformly on `U` to `e ∘ g`, continuous at
  -- `(s₀, t₀)`, and `e` is a closed embedding of the compact manifold.
  have hpt : Tendsto (fun p : ℕ × ℝ ↦ u p.1 (s₀, p.2)) (atTop ×ˢ 𝓝 t₀) (𝓝 α) := by
    rw [(he.isClosedEmbedding he_inj).isInducing.tendsto_nhds_iff]
    have h1 := tendstoLocallyUniformlyOn_iff_forall_tendsto.1 hconv (s₀, t₀) hs₀
    rw [nhdsWithin_eq_nhds.2 hUn] at h1
    exact (((he.continuousAt.comp hgc).tendsto).comp hw).congr_uniformity (h1.comp hmap)
  -- The coordinate derivatives converge locally uniformly near `(s₀, t₀)`, to a continuous limit.
  have hS : U ∩ g ⁻¹' (extChartAt I α).source ∈ 𝓝 (s₀, t₀) :=
    inter_mem hUn (hgc.preimage_mem_nhds (extChartAt_source_mem_nhds' hz))
  have hgz : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 1 g (s₀, t₀) := hg.contMDiffAt hUn
  have hdc : ContinuousAt (fderiv ℝ (extChartAt I α ∘ g)) (s₀, t₀) :=
    (((contMDiffAt_iff_target_of_mem_source (by rwa [← extChartAt_source I])).1
      hgz).2.contDiffAt.fderiv_right (m := 0) (by norm_num)).continuousAt
  have h2 := tendstoLocallyUniformlyOn_iff_forall_tendsto.1 (hd α) (s₀, t₀) ⟨hs₀, hz⟩
  rw [nhdsWithin_eq_nhds.2 hS] at h2
  have hfd : Tendsto (fun p : ℕ × ℝ ↦ fderiv ℝ (extChartAt I α ∘ u p.1) (s₀, p.2))
      (atTop ×ˢ 𝓝 t₀) (𝓝 (fderiv ℝ (extChartAt I α ∘ g) (s₀, t₀))) :=
    (hdc.tendsto.comp hw).congr_uniformity (h2.comp hmap)
  -- The velocity of a loop is the derivative of the cylinder along `(0, 1)`, whose convergence in
  -- the tangent bundle follows from that of the coordinate derivatives.
  have hcv {P : ℝ × ℝ → M} {s t : ℝ} (hP : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I P (s, t)) :
      Manifold.curveVelocity I (fun τ ↦ P (s, τ)) t = mfderiv 𝓘(ℝ, ℝ × ℝ) I P (s, t) (0, 1) :=
    Manifold.curveVelocity_eq_mfderiv_snd (f := fun a b ↦ P (a, b)) hP
  rw [hcv (hgz.mdifferentiableAt one_ne_zero)]
  refine (tendsto_tangentBundle_mfderiv_of_tendsto_fderiv_extChartAt_comp (Q := fun p ↦ u p.1)
    (z := fun p ↦ (s₀, p.2)) hgc hz
    (hev.mono fun p hp ↦ ((hp.1 _ hp.2).mdifferentiableAt (hU.mem_nhds hp.2)).continuousAt) hpt
    (0, 1) (((ContinuousLinearMap.apply ℝ E ((0 : ℝ), (1 : ℝ))).continuous.tendsto _).comp
      hfd)).congr' (hev.mono fun p hp ↦ ?_)
  simp only [hcv ((hp.1 _ hp.2).mdifferentiableAt (hU.mem_nhds hp.2))]

end TauCeti
