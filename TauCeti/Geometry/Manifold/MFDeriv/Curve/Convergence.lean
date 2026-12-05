/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.MFDeriv.Curve
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Topology.VectorBundle.Trivialization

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
(`TauCeti.tendsto_tangentBundle_curveVelocity_of_tendstoLocallyUniformly`): read in the tangent
coordinates of the chart at `g(s₀, t₀)`, the velocity of a loop is the coordinate derivative of
the cylinder along `(0, 1)`.
-/

public section

open Filter Function Set Topology
open scoped Manifold Uniformity

namespace TauCeti

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I 1 M]
  [CompactSpace M] [UniformSpace F] [T2Space F] {g : ℝ × ℝ → M}

/-- **Loops of converging cylinders converge in `C¹`.** Let `C¹` maps `u_k` of the plane `ℝ × ℝ`
converge to a `C¹` map `g` locally uniformly after an injective continuous map `e` of the compact
manifold `M` into a Hausdorff uniform space, and let their derivatives converge locally uniformly in
every extended chart. Then for every `s₀` and `t₀` the points `u_k(s₀, t)` with the velocities of
the loops `τ ↦ u_k(s₀, τ)` converge in the tangent bundle to `g(s₀, t₀)` with the velocity of
`τ ↦ g(s₀, τ)`, jointly as `k → ∞` and `t → t₀`. -/
theorem tendsto_tangentBundle_curveVelocity_of_tendstoLocallyUniformly {e : M → F}
    (he : Continuous e) (he_inj : Injective e) {u : ℕ → ℝ × ℝ → M}
    (hu : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 (u k)) (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 g)
    (hconv : TendstoLocallyUniformly (fun k ↦ e ∘ u k) (e ∘ g) atTop)
    (hd : ∀ α, TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (extChartAt I α ∘ u k))
      (fderiv ℝ (extChartAt I α ∘ g)) atTop (g ⁻¹' (extChartAt I α).source)) (s₀ t₀ : ℝ) :
    Tendsto (fun p : ℕ × ℝ ↦ (⟨u p.1 (s₀, p.2),
        Manifold.curveVelocity I (fun τ ↦ u p.1 (s₀, τ)) p.2⟩ : TangentBundle I M))
      (atTop ×ˢ 𝓝 t₀) (𝓝 ⟨g (s₀, t₀), Manifold.curveVelocity I (fun τ ↦ g (s₀, τ)) t₀⟩) := by
  set α := g (s₀, t₀)
  set T := trivializationAt E (TangentSpace I) α
  have hz : g (s₀, t₀) ∈ (extChartAt I α).source := mem_extChartAt_source α
  have hT {x : M} (hx : x ∈ (extChartAt I α).source) : x ∈ T.baseSet := by
    rwa [TangentBundle.trivializationAt_baseSet, ← extChartAt_source I]
  have hw : Tendsto (fun p : ℕ × ℝ ↦ (s₀, p.2)) (atTop ×ˢ 𝓝 t₀) (𝓝 (s₀, t₀)) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_snd.mono_left (le_of_eq rfl))
  have hmap : Tendsto (fun p : ℕ × ℝ ↦ (p.1, (s₀, p.2))) (atTop ×ˢ 𝓝 t₀)
      (atTop ×ˢ 𝓝 (s₀, t₀)) :=
    tendsto_fst.prodMk hw
  -- The points converge: `e ∘ u_k` converges locally uniformly to the continuous `e ∘ g`, and `e`
  -- is a closed embedding of the compact manifold.
  have hpt : Tendsto (fun p : ℕ × ℝ ↦ u p.1 (s₀, p.2)) (atTop ×ˢ 𝓝 t₀) (𝓝 α) := by
    rw [(he.isClosedEmbedding he_inj).isInducing.tendsto_nhds_iff]
    exact (((he.comp hg.continuous).tendsto _).comp hw).congr_uniformity
      ((tendstoLocallyUniformly_iff_forall_tendsto.1 hconv (s₀, t₀)).comp hmap)
  -- In the tangent coordinates of the chart at `α`, `mfderiv` is the coordinate derivative, and the
  -- velocity of a loop is the derivative of the cylinder along `(0, 1)`.
  have hcoord {P : ℝ × ℝ → M} {w : ℝ × ℝ} (hP : ContinuousAt P w)
      (hPw : P w ∈ (extChartAt I α).source) :
      T.continuousLinearMapAt ℝ (P w) (mfderiv 𝓘(ℝ, ℝ × ℝ) I P w (0, 1)) =
        fderiv ℝ (extChartAt I α ∘ P) w (0, 1) := by
    rw [← hP.symmL_fderiv_extChartAt_comp_apply hPw,
      Bundle.Trivialization.continuousLinearMapAt_symmL _ (hT hPw)]
  have hcv {P : ℝ × ℝ → M} {s t : ℝ} (hP : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I P (s, t)) :
      Manifold.curveVelocity I (fun τ ↦ P (s, τ)) t = mfderiv 𝓘(ℝ, ℝ × ℝ) I P (s, t) (0, 1) :=
    Manifold.curveVelocity_eq_mfderiv_snd (f := fun a b ↦ P (a, b)) hP
  refine (T.tendsto_mk_nhds_mk_iff ℝ (hT hz)).2 ⟨hpt, ?_⟩
  rw [hcv ((hg _).mdifferentiableAt one_ne_zero), hcoord hg.continuous.continuousAt hz]
  -- The coordinate derivatives converge locally uniformly near `(s₀, t₀)`, to a continuous limit.
  have hS : g ⁻¹' (extChartAt I α).source ∈ 𝓝 (s₀, t₀) :=
    hg.continuous.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds' hz)
  have hdc : ContinuousAt (fderiv ℝ (extChartAt I α ∘ g)) (s₀, t₀) :=
    (((contMDiffAt_iff_target_of_mem_source (by rwa [← extChartAt_source I])).1
      (hg (s₀, t₀))).2.contDiffAt.fderiv_right (m := 0) (by norm_num)).continuousAt
  have h2 := tendstoLocallyUniformlyOn_iff_forall_tendsto.1 (hd α) (s₀, t₀) hz
  rw [nhdsWithin_eq_nhds.2 hS] at h2
  have hfd : Tendsto (fun p : ℕ × ℝ ↦ fderiv ℝ (extChartAt I α ∘ u p.1) (s₀, p.2))
      (atTop ×ˢ 𝓝 t₀) (𝓝 (fderiv ℝ (extChartAt I α ∘ g) (s₀, t₀))) :=
    (hdc.tendsto.comp hw).congr_uniformity (h2.comp hmap)
  have hsrc : ∀ᶠ p in atTop ×ˢ 𝓝 t₀, u p.1 (s₀, p.2) ∈ (extChartAt I α).source :=
    hpt (extChartAt_source_mem_nhds' hz)
  refine ((ContinuousLinearMap.apply ℝ E ((0 : ℝ), (1 : ℝ))).continuous.tendsto _ |>.comp
    hfd).congr' ?_
  filter_upwards [hsrc] with p hp
  rw [hcv ((hu p.1 _).mdifferentiableAt one_ne_zero),
    hcoord (hu p.1).continuous.continuousAt hp]
  rfl

end TauCeti
