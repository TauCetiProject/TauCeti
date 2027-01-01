/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import TauCeti.Analysis.Calculus.MeanValue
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
  let _ : NormedSpace ℝ E := .restrictScalars ℝ 𝕜 E
  let _ : NormedSpace ℝ F := .restrictScalars ℝ 𝕜 F
  have hg' (x : E) (hx : x ∈ s) := (hg x hx).restrict_scalars ℝ
  obtain ⟨δ₁, hδ₁, hdiff⟩ := hs.exists_cthickening_subset_open
    (isOpen_setOfPred_eventually_nhds (p := fun x ↦ DifferentiableAt ℝ g x))
    fun x hx ↦ ((hg' x hx).eventually (by simp)).mono fun y hy ↦ hy.differentiableAt two_ne_zero
  obtain ⟨K, δ₂, hδ₂, hK⟩ := hs.exists_lipschitzOnWith_cthickening (f := fderiv ℝ g) fun x hx ↦
    ((hg' x hx).fderiv_right (m := 1) (by norm_num)).exists_lipschitzOnWith
  refine ⟨K, K.coe_nonneg, min δ₁ δ₂, lt_min hδ₁ hδ₂, fun p hp q hq w hw ↦ ?_⟩
  have hseg {x : E} (hx : x ∈ s) : segment ℝ x (x + w) ⊆ cthickening (min δ₁ δ₂) s :=
    ((convex_closedBall x _).segment_subset (mem_closedBall_self (lt_min hδ₁ hδ₂).le)
      (by simpa [mem_closedBall, dist_eq_norm] using hw)).trans (closedBall_subset_cthickening hx _)
  have h := (hK.mono (cthickening_mono (min_le_right δ₁ δ₂) s)).holderOnWith
  rw [sub_sub_sub_comm]
  simpa [dist_eq_norm] using h.norm_image_sub_sub_sub_le
    (fun z hz ↦ (hdiff (cthickening_mono (min_le_left δ₁ δ₂) s hz)).self_of_nhds.hasFDerivAt
      |>.hasFDerivWithinAt)
    (hseg hp) (hseg hq)
