/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Topology.MetricSpace.Thickening

/-!
# Distance to a convex set

Distance to a convex set is a convex function. Its epigraph describes the closed parallel
sets with a variable radius, so convexity allows Prékopa–Leindler to be applied to their masses.
No closedness, completeness or existence of a nearest point is required.

Every ball about a point outside the closure of a convex set contains points whose distance to the
set exceeds the radius of the ball. Equivalently, a point lies in the closure of a convex set as
soon as some ball about it lies in the closed neighbourhood of the set of the same radius
(`Convex.mem_closure_of_ball_subset_cthickening`). Convexity is needed: the ball of radius `1` about
`0` lies in the closed `1`-neighbourhood of `{-1, 1}` in `ℝ`.
-/

public section

open Metric Set

/-- The distance to a convex set is convex, including when the set is empty. -/
theorem Convex.convexOn_infDist {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (hs : Convex ℝ s) : ConvexOn ℝ univ (fun x ↦ infDist x s) := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simpa using convexOn_const (s := (univ : Set E)) (0 : ℝ) convex_univ
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨u, hu, hxu⟩ := (infDist_lt_iff hne).1 (lt_add_of_pos_right (infDist x s) hε)
  obtain ⟨v, hv, hyv⟩ := (infDist_lt_iff hne).1 (lt_add_of_pos_right (infDist y s) hε)
  calc
    infDist (a • x + b • y) s ≤ dist (a • x + b • y) (a • u + b • v) :=
      infDist_le_dist_of_mem (hs hu hv ha hb hab)
    _ ≤ a * dist x u + b * dist y v :=
      (dist_add_add_le _ _ _ _).trans_eq (by
        rw [dist_smul₀, dist_smul₀, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
    _ ≤ a * (infDist x s + ε) + b * (infDist y s + ε) := by gcongr
    _ = a • infDist x s + b • infDist y s + ε := by
      simp only [smul_eq_mul]
      linear_combination ε * hab

/-- If a ball of radius `ε > 0` about `x` lies in the closed `ε`-neighbourhood of a convex set `s`,
then `x` lies in the closure of `s`. -/
theorem Convex.mem_closure_of_ball_subset_cthickening {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {s : Set E} (hs : Convex ℝ s) {x : E} {ε : ℝ} (hε : 0 < ε)
    (h : ball x ε ⊆ Metric.cthickening ε s) : x ∈ closure s := by
  have hne : s.Nonempty := by
    by_contra hs
    simpa [not_nonempty_iff_eq_empty.1 hs] using h (mem_ball_self hε)
  have hle {z : E} (hz : z ∈ closedBall x ε) : infDist z s ≤ ε := by
    rw [← closure_ball x hε.ne'] at hz
    exact (TauCeti.mem_cthickening_iff_infDist_le hne hε.le).1
      (closure_minimal h isClosed_cthickening hz)
  by_contra hx
  have hδ : 0 < infDist x s := (infDist_pos_iff_notMem_closure hne).1 hx
  set δ := infDist x s
  -- Let `y ∈ s` be almost nearest to `x`, at distance `d`, and move from `x` away from `y` by `ε`.
  -- By convexity the distance to `s` grows at rate at least `δ / d`, so it exceeds `ε`.
  obtain ⟨y, hy, hxy⟩ :=
    (infDist_lt_iff hne).1 (lt_add_of_pos_right δ (by positivity : 0 < δ ^ 2 / ε))
  have hδd : δ ≤ dist x y := infDist_le_dist_of_mem hy
  set d := dist x y with hd
  have hd0 : 0 < d := hδ.trans_le hδd
  have hz : x + (ε / d) • (x - y) ∈ closedBall x ε := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, ← dist_eq_norm, ← hd,
      Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hd0.ne']
  have key := hs.convexOn_infDist.2 (mem_univ (x + (ε / d) • (x - y))) (mem_univ y)
    (by positivity : 0 ≤ d / (d + ε)) (by positivity : 0 ≤ ε / (d + ε)) (by field_simp)
  have hx' : (d / (d + ε)) • (x + (ε / d) • (x - y)) + (ε / (d + ε)) • y = x := by
    match_scalars <;> field_simp
    ring
  simp only [hx', infDist_zero_of_mem hy, smul_eq_mul, mul_zero, add_zero] at key
  have h1 : δ * (d + ε) ≤ d * ε := by
    rw [← le_div_iff₀ (by positivity), mul_div_right_comm]
    exact key.trans (by gcongr; exact hle hz)
  have h2 : d * ε < δ * ε + δ ^ 2 := by
    have := (mul_lt_mul_iff_left₀ hε).2 hxy
    rwa [add_mul, div_mul_cancel₀ _ hε.ne'] at this
  nlinarith [mul_le_mul_of_nonneg_left hδd hδ.le]
