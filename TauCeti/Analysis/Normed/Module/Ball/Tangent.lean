/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.StrictConvexSpace
public import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Internally tangent balls at boundary points of an open set

Let `Z` be an open set in a proper strictly convex space, for instance a Euclidean space. Not every
boundary point of `Z` lies on the sphere of a ball inside `Z`, but such points are dense in the
boundary: near every boundary point there is a point `p ∉ Z` and a closed ball which has `p` on its
sphere and lies in `Z` except for `p` (`IsOpen.exists_closedBall_sdiff_singleton_subset`). To find
it, take the largest open ball inside `Z` about a point of `Z` near the given boundary point, and
halve its radius while keeping a point `p` where it touches the complement. This is how continuation
across level sets of a distance function gives unique continuation on connected open sets.
-/

public section

open Metric Set
open scoped Topology

/-- **An internally tangent ball.** Let `q` be a boundary point of an open set `Z` in a proper
strictly convex space. Every neighbourhood of `q` contains a point `p ∉ Z` with a closed ball,
centred at some `m ≠ p` and with `p` on its sphere, which lies in `Z` except for `p`. -/
theorem IsOpen.exists_closedBall_sdiff_singleton_subset {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [StrictConvexSpace ℝ E] [ProperSpace E] {Z U : Set E} (hZ : IsOpen Z) {q : E}
    (hq : q ∈ closure Z) (hqZ : q ∉ Z) (hU : U ∈ 𝓝 q) :
    ∃ p ∈ U, p ∉ Z ∧ ∃ m ≠ p, closedBall m (dist p m) \ {p} ⊆ Z := by
  -- The largest ball inside `Z` centred at a point `y ∈ Z` near `q` has a point `p ∉ Z` on its
  -- boundary, which is near `q` as well.
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨y, hyZ, hyq⟩ := Metric.mem_closure_iff.1 hq (r / 2) (half_pos hr)
  obtain ⟨p, hpZ, hpy⟩ := hZ.isClosed_compl.exists_infDist_eq_dist ⟨q, hqZ⟩ y
  have hle : dist y p ≤ dist y q := hpy ▸ infDist_le_dist_of_mem hqZ
  have hpy0 : y ≠ p := fun h ↦ hpZ (h ▸ hyZ)
  -- The ball of half the radius internally tangent at `p` touches the complement only at `p`.
  have hym : dist y (midpoint ℝ y p) = dist y p / 2 := by simp [div_eq_inv_mul]
  have hpm : dist p (midpoint ℝ y p) = dist y p / 2 := by simp [div_eq_inv_mul]
  refine ⟨p, hrU (mem_ball.2 ?_), hpZ, midpoint ℝ y p, fun h ↦ hpy0 (by simpa using h),
    fun x ⟨hx, hxp⟩ ↦ ?_⟩
  · rw [dist_comm] at hyq
    linarith [dist_triangle p y q, dist_comm p y, dist_comm q y]
  by_contra hxZ
  have hyx : dist y p ≤ dist y x := hpy ▸ infDist_le_dist_of_mem hxZ
  rw [mem_closedBall, hpm, dist_comm] at hx
  have htri := dist_triangle y (midpoint ℝ y p) x
  have hmid : midpoint ℝ y p = midpoint ℝ y x := eq_midpoint_of_dist_eq_half (by linarith)
    (by linarith)
  rw [midpoint_eq_midpoint_iff_vsub_eq_vsub, vsub_self, eq_comm, vsub_eq_zero_iff_eq] at hmid
  exact hxp (mem_singleton_iff.2 hmid)
