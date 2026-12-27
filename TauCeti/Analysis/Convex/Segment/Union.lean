/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Normed.Module.Convex

/-!
# The union of the segments between two maps

For maps `f` and `g` into a vector space, the union of the segments from `f x` to `g x` over
`x ∈ K` is the region swept out by `K` under the straight-line homotopy from `f` to `g`. It contains
the support of the homotopy currents of this homotopy. It is compact if `K` is compact and `f` and
`g` are continuous on `K` (`IsCompact.biUnion_segment_of_continuousOn`); this file shows that it is
stable under uniform approximation of `f` and `g`.

## Main results

* `TendstoUniformlyOn.eventually_biUnion_segment_subset_thickening`: for maps which converge
  uniformly on `K` to `f` and `g`, it eventually lies in every thickening of the union for `f` and
  `g`.
-/

public section

open Set Filter
open scoped Topology

variable {X : Type*} {K : Set X}

/-- If `fs` and `gs` converge uniformly on `K` to `f` and `g`, then the segments from `fs j x` to
`gs j x`, `x ∈ K`, eventually lie in every thickening of the union of the segments from `f x` to
`g x`. -/
theorem TendstoUniformlyOn.eventually_biUnion_segment_subset_thickening {ι E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {l : Filter ι} {f g : X → E} {fs gs : ι → X → E}
    (hf : TendstoUniformlyOn fs f l K) (hg : TendstoUniformlyOn gs g l K) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ j in l, (⋃ x ∈ K, segment ℝ (fs j x) (gs j x)) ⊆
      Metric.thickening δ (⋃ x ∈ K, segment ℝ (f x) (g x)) := by
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hf δ hδ,
    Metric.tendstoUniformlyOn_iff.1 hg δ hδ] with j hfj hgj
  refine iUnion₂_subset fun x hx y ⟨a, b, ha, hb, hab, hy⟩ ↦ Metric.mem_thickening_iff.2
    ⟨a • f x + b • g x, mem_biUnion hx ⟨a, b, ha, hb, hab, rfl⟩, ?_⟩
  -- The ball of radius `δ` about zero is convex, and contains both differences.
  have h := convex_ball (0 : E) δ (mem_ball_zero_iff.2 (dist_eq_norm (f x) _ ▸ hfj x hx))
    (mem_ball_zero_iff.2 (dist_eq_norm (g x) _ ▸ hgj x hx)) ha hb hab
  rw [← hy, dist_comm, dist_eq_norm, ← mem_ball_zero_iff]
  convert h using 1
  module
