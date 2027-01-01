/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Convex
public import TauCeti.Topology.MetricSpace.Plump

import TauCeti.Analysis.Normed.Module.Convex

/-!
# Plump sets in normed spaces

A bounded convex set with an interior point is plump: if `B(c, ρ) ⊆ s ⊆ closedBall c M`, then for
`x ∈ s` and `0 < r ≤ M + ρ` the homothety with centre `x` and ratio `r / (M + ρ) ≤ 1` maps `B(c, ρ)`
to a ball inside `B(x, r) ∩ s`. In a nontrivial normed space the ratio of a nonempty set that is
plump up to some positive scale is at most one.

## Main statements

* `Set.IsPlump.le_one`: the ratio of a nonempty plump set is at most one, in a nontrivial normed
  space.
* `Convex.isPlump`: bounded convex sets that contain a ball are plump.
-/

public section

open Metric Set

/-- In a nontrivial normed space the ratio of a nonempty set that is plump up to a scale `R > 0` is
at most one. -/
theorem Set.IsPlump.le_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    {s : Set E} {R δ : ℝ} (hs : s.IsPlump R δ) (hR : 0 < R) (hne : s.Nonempty) : δ ≤ 1 := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨y, hy⟩ := hs.exists_ball_subset hx hR le_rfl
  by_contra! hδ
  have h := diam_mono (hy.trans inter_subset_left) isBounded_ball
  rw [diam_ball_eq y (by positivity), diam_ball_eq x hR.le] at h
  nlinarith

/-- A convex set that contains the ball `B(c, ρ)` and is contained in the closed ball of radius `M`
around `c` is plump up to the scale `M + ρ`, with ratio `ρ / (M + ρ)`. -/
theorem Convex.isPlump {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} {c : E}
    {M ρ : ℝ} (hs : Convex ℝ s) (hc : ball c ρ ⊆ s)
    (hM : s ⊆ closedBall c M) : s.IsPlump (M + ρ) (ρ / (M + ρ)) := by
  refine Set.isPlump_iff.2 fun x hx r hr ↦ ⟨x + (r / (M + ρ)) • (c - x), ?_⟩
  have hxc : ‖c - x‖ ≤ M := by simpa [norm_sub_rev] using mem_closedBall_iff_norm.1 (hM hx)
  rw [div_mul_comm, inter_comm]
  exact (hs.ball_add_smul_sub_subset_interior_inter_ball hc (subset_closure hx) (by gcongr)
    hr.1.le hr.2).trans (inter_subset_inter_left _ interior_subset)
