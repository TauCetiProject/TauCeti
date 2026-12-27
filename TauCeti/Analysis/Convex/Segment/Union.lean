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

For maps `f` and `g` into a real vector space, the union of the segments from `f x` to `g x` over
`x ∈ K` is the region swept out by `K` under the straight-line homotopy from `f` to `g`. It contains
the support of the homotopy currents of this homotopy.

## Main results

* `IsCompact.biUnion_segment`: it is compact if `K` is compact and `f` and `g` are continuous on
  `K`.
* `TendstoUniformlyOn.eventually_biUnion_segment_subset_thickening`: for maps which converge
  uniformly on `K` to `f` and `g`, it eventually lies in every thickening of the union for `f` and
  `g`.
-/

public section

open Set Filter
open scoped Topology

variable {X : Type*} {K : Set X}

/-- The union of the segments from `f x` to `g x` over a compact set is compact if `f` and `g` are
continuous on it. -/
theorem IsCompact.biUnion_segment {E : Type*} [TopologicalSpace X] [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] {f g : X → E} (hK : IsCompact K)
    (hf : ContinuousOn f K) (hg : ContinuousOn g K) :
    IsCompact (⋃ x ∈ K, segment ℝ (f x) (g x)) := by
  have h : (⋃ x ∈ K, segment ℝ (f x) (g x)) =
      (fun p : X × ℝ ↦ (1 - p.2) • f p.1 + p.2 • g p.1) '' (K ×ˢ Icc (0 : ℝ) 1) := by
    simp only [segment_eq_image, ← image_uncurry_prod, ← iUnion_image_left]
    rfl
  rw [h]
  exact (hK.prod isCompact_Icc).image_of_continuousOn <|
    ((continuousOn_const.sub continuousOn_snd).smul
      (hf.comp continuousOn_fst fun p hp ↦ (mem_prod.1 hp).1)).add
        (continuousOn_snd.smul (hg.comp continuousOn_fst fun p hp ↦ (mem_prod.1 hp).1))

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
