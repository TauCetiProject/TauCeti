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
# Convex sets are plump

A bounded convex set with an interior point is plump: if `B(c, ρ) ⊆ s ⊆ closedBall c M`, then for
`x ∈ s` and `0 < r ≤ M + ρ` the homothety with centre `x` and ratio `r / (M + ρ) ≤ 1` maps `B(c, ρ)`
to a ball inside `B(x, r) ∩ s`.

## Main statements

* `Convex.isPlump`: bounded convex sets that contain a ball are plump.
-/

public section

open Metric Set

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
