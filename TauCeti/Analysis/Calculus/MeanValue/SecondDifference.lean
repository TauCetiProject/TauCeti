/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Topology.MetricSpace.Lipschitz.Compact

/-!
# Second differences along a compact set

If `g` is `C²` at the points of a compact set `s`, its increments `g (p + w) - g p` over a short
vector `w` depend on the base point `p ∈ s` in a Lipschitz way, with a constant proportional to
`‖w‖` (`IsCompact.exists_norm_image_add_sub_sub_le`). The points `p`, `q ∈ s` may be far apart, and
the segment between them need not be close to `s`.
-/

public section

open Metric Set

/-- **Second differences along a compact set.** If `g` is `C²` at every point of a compact set `s`,
then there are `K ≥ 0` and `δ > 0` such that
`‖(g (p + w) - g p) - (g (q + w) - g q)‖ ≤ K ‖p - q‖ ‖w‖` for all `p, q ∈ s` and `‖w‖ ≤ δ`. -/
theorem IsCompact.exists_norm_image_add_sub_sub_le {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {g : E → F} {s : Set E} (hs : IsCompact s) (hg : ∀ x ∈ s, ContDiffAt 𝕜 2 g x) :
    ∃ K ≥ (0 : ℝ), ∃ δ > (0 : ℝ), ∀ p ∈ s, ∀ q ∈ s, ∀ w : E, ‖w‖ ≤ δ →
      ‖(g (p + w) - g p) - (g (q + w) - g q)‖ ≤ K * ‖p - q‖ * ‖w‖ := by
  obtain ⟨δ₁, hδ₁, hdiff⟩ := hs.exists_cthickening_subset_open
    (isOpen_setOfPred_eventually_nhds (p := fun x ↦ DifferentiableAt 𝕜 g x))
    fun x hx ↦ ((hg x hx).eventually (by simp)).mono fun y hy ↦ hy.differentiableAt two_ne_zero
  obtain ⟨K, δ₂, hδ₂, hK⟩ := hs.exists_lipschitzOnWith_cthickening (f := fderiv 𝕜 g) fun x hx ↦
    ((hg x hx).fderiv_right (m := 1) (by norm_num)).exists_lipschitzOnWith
  refine ⟨K, K.coe_nonneg, min δ₁ δ₂, lt_min hδ₁ hδ₂, fun p hp q hq w hw ↦ ?_⟩
  have hmem {δ : ℝ} (hδ : min δ₁ δ₂ ≤ δ) {x : E} (hx : x ∈ s) {v : E}
      (hv : v ∈ closedBall (0 : E) (min δ₁ δ₂)) : x + v ∈ cthickening δ s :=
    closedBall_subset_cthickening hx δ (by
      simpa [dist_eq_norm] using (mem_closedBall_zero_iff.1 hv).trans hδ)
  have hd {x : E} (hx : x ∈ s) {v : E} (hv : v ∈ closedBall (0 : E) (min δ₁ δ₂)) :
      HasFDerivAt (fun v ↦ g (x + v)) (fderiv 𝕜 g (x + v)) v :=
    (hasFDerivAt_comp_add_left x).2
      (hdiff (hmem (min_le_left _ _) hx hv)).self_of_nhds.hasFDerivAt
  let _ : NormedSpace ℝ E := .restrictScalars ℝ 𝕜 E
  -- The mean value inequality for `v ↦ g (p + v) - g (q + v)` on a ball around `0`.
  have h := (convex_closedBall (0 : E) (min δ₁ δ₂)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun v ↦ g (p + v) - g (q + v)) (C := K * ‖p - q‖)
    (fun v hv ↦ ((hd hp hv).sub (hd hq hv)).hasFDerivWithinAt)
    (fun v hv ↦ (hK.norm_sub_le (hmem (min_le_right _ _) hp hv)
      (hmem (min_le_right _ _) hq hv)).trans_eq (by rw [add_sub_add_right_eq_sub]))
    (mem_closedBall_self (lt_min hδ₁ hδ₂).le) (mem_closedBall_zero_iff.2 hw)
  simp only [add_zero, sub_zero] at h
  rwa [sub_sub_sub_comm]
