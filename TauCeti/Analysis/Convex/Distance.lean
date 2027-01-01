/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import TauCeti.Analysis.Convex.Parallel
import TauCeti.Topology.MetricSpace.HausdorffDistance
import TauCeti.Topology.MetricSpace.Thickening

/-!
# Distance to a convex set

Distance to a convex set is a convex function. Its epigraph describes the closed parallel
sets with a variable radius, so convexity allows Prékopa–Leindler to be applied to their masses.
No closedness, completeness or existence of a nearest point is required.

The distance to the complement of a convex set is concave on that set
(`Convex.concaveOn_infDist_compl`); no openness is required.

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
  -- Move from `x` by `ε` away from a point `y ∈ s` at distance `d`. The distance to `s` grows at
  -- least linearly along this ray, at rate at least `δ / d`, and stays at most `ε`. So `d` is at
  -- least `δ ε / (ε - δ)`, and so is `δ`, which is absurd.
  have h1 : δ * ε ≤ (ε - δ) * δ := le_mul_infDist hne fun y hy ↦ by
    have hd0 : 0 < dist x y := hδ.trans_le (infDist_le_dist_of_mem hy)
    set d := dist x y with hd
    have hz : x + (ε / d) • (x - y) ∈ closedBall x ε := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, ← dist_eq_norm, ← hd,
        Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hd0.ne']
    have key := (hs.starConvex hy).mul_infDist_le_infDist_add_smul_sub (x := x)
      (le_add_of_nonneg_right (by positivity : 0 ≤ ε / d))
    rw [add_smul, one_smul, ← add_assoc, add_sub_cancel] at key
    have := mul_le_mul_of_nonneg_left (key.trans (hle hz)) hd0.le
    field_simp at this
    linarith
  nlinarith

/-- The distance to the complement of a convex set is concave on that set, including when the
complement is empty. -/
theorem Convex.concaveOn_infDist_compl {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (hs : Convex ℝ s) : ConcaveOn ℝ s (fun x ↦ infDist x sᶜ) := by
  rcases sᶜ.eq_empty_or_nonempty with he | hne
  · rw [he]
    simpa only [infDist_empty] using concaveOn_const (s := s) (0 : ℝ) hs
  refine ⟨hs, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  refine (le_infDist hne).2 fun w hw ↦ ?_
  by_contra hlt
  set z := a • x + b • y
  set D := a * infDist x sᶜ + b * infDist y sᶜ
  have hq : ‖w - z‖ < D := by
    rw [← dist_eq_norm, dist_comm]
    exact lt_of_not_ge hlt
  have hD : 0 < D := (norm_nonneg _).trans_lt hq
  -- Distribute the displacement from `z` proportionally to the two distances.
  have key (p : E) (hp : p ∈ s) : p + (infDist p sᶜ / D) • (w - z) ∈ s := by
    rcases (infDist_nonneg (x := p) (s := sᶜ)).eq_or_lt with h0 | hpos
    · simpa [← h0] using hp
    · apply ball_infDist_compl_subset (x := p)
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (div_nonneg hpos.le hD.le)]
      calc infDist p sᶜ / D * ‖w - z‖ < infDist p sᶜ / D * D :=
            mul_lt_mul_of_pos_left hq (div_pos hpos hD)
        _ = infDist p sᶜ := div_mul_cancel₀ _ hD.ne'
  have hsum : a * (infDist x sᶜ / D) + b * (infDist y sᶜ / D) = 1 := by
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
    exact div_self hD.ne'
  apply hw
  have heq : a • (x + (infDist x sᶜ / D) • (w - z)) +
      b • (y + (infDist y sᶜ / D) • (w - z)) = w := by
    -- `z` was introduced by `set`, so unfolding it is definitional.
    rw [show z = a • x + b • y from rfl]
    linear_combination (norm := module) hsum • (w - (a • x + b • y))
  rw [← heq]
  exact hs (key x hx) (key y hy) ha hb hab
