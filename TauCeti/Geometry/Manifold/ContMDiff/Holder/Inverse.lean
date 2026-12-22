/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiff.Holder
import TauCeti.Analysis.Holder.Inverse
import TauCeti.Geometry.Manifold.ContMDiff.Defs
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Topology.MetricSpace.Holder

/-!
# Hölder regularity of local inverses between manifolds

Let `1 ≤ k` and `α ≤ 1`, and let `g : N → M` be a `C^k` local inverse of `f : M → N` near `y`:
`g ∘ f` is the identity near `g y` and `f ∘ g` is the identity near `y`. If `f` is `C^{k,α}` at
`g y`, then `g` is `C^{k,α}` at `y` (`TauCeti.ContMDiffHolderAt.of_local_inverse`). Boundary and
corners are allowed.

In the preferred charts at `g y` and `y`, the representatives `F` of `f` and `G` of `g` are
mutually inverse between a relative ball `t` of `Set.range J` and its preimage under `F` inside a
relative ball of `Set.range I`, once both balls are small enough for `g ∘ f` and `f ∘ g` to be
the identity on their images in the manifolds. The Euclidean estimate
`ContDiffOn.exists_holderOnWith_iteratedFDerivWithin_of_invOn`, which works within sets with
unique derivatives, then bounds the `k`th derivative of `G` near the chart image of `y`.

This is the local statement behind the Hölder regularity of the inverse of a `C^{k,α}`
diffeomorphism (`Diffeomorph.contMDiffHolderAt_symm`) and of the inverse of a local
diffeomorphism that is `C^{k,α}` (`PartialDiffeomorph.contMDiffHolderAt_symm`).
-/

public section

open Filter Set
open scoped ContDiff Manifold NNReal Topology

namespace TauCeti

variable {E E' H H' M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H] [TopologicalSpace H']
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} {k : ℕ} {α : ℝ≥0}

/-- **Hölder regularity of a local inverse.** For `1 ≤ k` and `α ≤ 1`, let `g` be `C^k` at `y`,
with `g ∘ f` the identity near `g y` and `f ∘ g` the identity near `y`. If `f` is `C^{k,α}` at
`g y`, then `g` is `C^{k,α}` at `y`. Boundary and corners are allowed. -/
theorem ContMDiffHolderAt.of_local_inverse {f : M → N} {g : N → M} {y : N} (hk : 1 ≤ k)
    (hα : α ≤ 1) (hf : ContMDiffHolderAt I J k α f (g y)) (hg : ContMDiffAt J I k g y)
    (hgf : ∀ᶠ x in 𝓝 (g y), g (f x) = x) (hfg : ∀ᶠ w in 𝓝 y, f (g w) = w) :
    ContMDiffHolderAt J I k α g y := by
  -- A relative ball `S` around the chart image of `g y` on which `f` passes the chart test and
  -- whose image in `M` lies where `g ∘ f` is the identity.
  obtain ⟨r, hr, C, hdom, hFd, hFH⟩ := hf.exists_chartBall_subset hgf
  simp only [writtenInExtChartAt, hfg.self_of_nhds] at hdom hFd hFH
  -- The representatives `F` of `f` at `g y` and `G` of `g` at `y`, in the same pair of charts.
  set φ := extChartAt I (g y)
  set ψ := extChartAt J y
  set F := ψ ∘ f ∘ φ.symm
  set G : E' → E := writtenInExtChartAt J I y g
  set S := range I ∩ Metric.ball (φ (g y)) r
  obtain ⟨R, hR, hGdom, hGd⟩ := hg.exists_contDiffOn_chartBall (by simp)
  have hw : ψ y ∈ range J := extChartAt_target_subset_range y (mem_extChartAt_target y)
  have hGw : G (ψ y) = φ (g y) := by simp [G, writtenInExtChartAt, ψ, φ]
  obtain ⟨δ, hδ, hGδ⟩ := Metric.continuousWithinAt_iff.1
    (hGd.continuousOn (ψ y) ⟨hw, Metric.mem_ball_self hR⟩) r hr
  -- Shrink the ball of `g` so that `f ∘ g` is the identity on its image in `N`.
  obtain ⟨δ', hδ', hδ'V⟩ := exists_ball_inter_range_subset_extChartAt (I := J) hfg
  -- On the relative ball `t` around `ψ y`, `F` and `G` are mutually inverse between `s` and `t`.
  have hρ₀ : 0 < min (min R δ) δ' := lt_min (lt_min hR hδ) hδ'
  set t := range J ∩ Metric.ball (ψ y) (min (min R δ) δ')
  have htR : t ⊆ range J ∩ Metric.ball (ψ y) R := inter_subset_inter_right _
    (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)))
  have htV : t ⊆ ψ.symm ⁻¹' {w | f (g w) = w} := fun w hw' ↦
    (hδ'V ⟨Metric.ball_subset_ball (min_le_right _ _) hw'.2, hw'.1⟩).2
  have hGS : MapsTo G t S := fun w hw' ↦
    ⟨extChartAt_target_subset_range (g y) (φ.map_source (hGdom (htR hw')).2), by
      rw [Metric.mem_ball, ← hGw]
      exact hGδ (htR hw') (lt_of_lt_of_le (Metric.mem_ball.1 hw'.2)
        ((min_le_left _ _).trans (min_le_right _ _)))⟩
  have hFG (w : E') (hw' : w ∈ t) : F (G w) = w := by
    simp only [F, G, writtenInExtChartAt, Function.comp_apply]
    rw [φ.left_inv (hGdom (htR hw')).2, htV hw', ψ.right_inv (hGdom (htR hw')).1]
  have hGF (z : E) (hz : z ∈ S) : G (F z) = z := by
    simp only [F, G, writtenInExtChartAt, Function.comp_apply]
    rw [ψ.left_inv (hdom hz).2.1, (hdom hz).2.2, φ.right_inv (hdom hz).1]
  set s := S ∩ F ⁻¹' t
  have hsS (z : E) (hz : z ∈ s) : F ⁻¹' t ∈ 𝓝[S] z := by
    filter_upwards [(hFd.continuousOn z hz.1).preimage_mem_nhdsWithin
      (Metric.isOpen_ball.mem_nhds hz.2.2), self_mem_nhdsWithin] with z' h₁ h₂
    exact ⟨extChartAt_target_subset_range y (ψ.map_source (hdom h₂).2.1), h₁⟩
  have hus : UniqueDiffOn ℝ s := fun z hz ↦
    ((I.uniqueDiffOn.inter Metric.isOpen_ball) z hz.1).mono_nhds
      (nhdsWithin_le_of_mem (Filter.inter_mem self_mem_nhdsWithin (hsS z hz)))
  have hFH' : HolderOnWith C α (iteratedFDerivWithin ℝ k F s) s :=
    (hFH.mono inter_subset_left).congr fun z hz ↦ (iteratedFDerivWithin_inter' (hsS z hz)).symm
  obtain ⟨ρ, hρ, L, hL⟩ := (hGd.mono htR).exists_holderOnWith_iteratedFDerivWithin_of_invOn
    (hFd.mono inter_subset_left) hk hα hus (J.uniqueDiffOn.inter Metric.isOpen_ball)
    (J.convex_range.inter (convex_ball _ _)) (fun z hz ↦ hz.2)
    (fun w hw' ↦ ⟨hGS hw', by rw [mem_preimage, hFG w hw']; exact hw'⟩)
    ⟨fun z hz ↦ hGF z hz.1, fun w hw' ↦ hFG w hw'⟩ ⟨hw, Metric.mem_ball_self hρ₀⟩
    self_mem_nhdsWithin hFH'
  exact contMDiffHolderAt_of_holderOnWith_inter_ball hg.continuousAt hρ₀ hρ
    (fun w hw' ↦ hGdom (htR hw')) (hGd.mono htR) hL

end TauCeti
