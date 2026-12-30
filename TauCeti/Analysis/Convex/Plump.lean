/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Convex
public import TauCeti.Topology.MetricSpace.Plump

/-!
# Plump sets in normed spaces

A bounded convex set with an interior point is plump: if `B(c, ρ) ⊆ s ⊆ closedBall c M`, then for
`x ∈ s` the homothety with centre `x` and ratio `r / (M + ρ)` maps `B(c, ρ)` to a ball inside
`B(x, r) ∩ s`. In a nontrivial normed space the ratio of a nonempty set that is plump up to some
positive scale is at most one.

## Main statements

* `TauCeti.IsPlump.le_one`: the ratio of a nonempty plump set is at most one, in a nontrivial normed
  space.
* `Convex.isPlump`: bounded convex sets that contain a ball are plump.
-/

public section

open Metric Set

/-- In a nontrivial normed space the ratio of a nonempty set that is plump up to a scale `R > 0` is
at most one. -/
theorem TauCeti.IsPlump.le_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    {s : Set E} {R δ : ℝ} (hs : IsPlump s R δ) (hR : 0 < R) (hne : s.Nonempty) : δ ≤ 1 := by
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
    (hM : s ⊆ closedBall c M) : TauCeti.IsPlump s (M + ρ) (ρ / (M + ρ)) := by
  refine TauCeti.isPlump_iff.2 fun x hx r hr ↦ ?_
  have hMρ : 0 < M + ρ := hr.1.trans_le hr.2
  set t : ℝ := r / (M + ρ) with ht
  have ht₀ : 0 < t := div_pos hr.1 hMρ
  have ht₁ : t ≤ 1 := (div_le_one hMρ).2 hr.2
  refine ⟨x + t • (c - x), fun y hy ↦ ?_⟩
  -- `y` is the image of a point `z ∈ B(c, ρ)` under the homothety with centre `x` and ratio `t`.
  set z : E := x + t⁻¹ • (y - x) with hz
  have hyz : y = x + t • (z - x) := by simp [hz, smul_smul, ht₀.ne']
  have hzc : ‖z - c‖ < ρ := by
    have h : y - (x + t • (c - x)) = t • (z - c) := by rw [hyz]; module
    rw [mem_ball_iff_norm, h, norm_smul, Real.norm_of_nonneg ht₀.le,
      show ρ / (M + ρ) * r = t * ρ by rw [ht]; ring] at hy
    exact lt_of_mul_lt_mul_left hy ht₀.le
  refine ⟨?_, ?_⟩
  · have hxc : ‖c - x‖ ≤ M := by simpa [norm_sub_rev] using mem_closedBall_iff_norm.1 (hM hx)
    have hzx : ‖z - x‖ < M + ρ := by
      linarith [norm_sub_le_norm_sub_add_norm_sub z c x]
    rw [mem_ball_iff_norm, hyz, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht₀.le]
    calc t * ‖z - x‖ < t * (M + ρ) := by gcongr
      _ = r := div_mul_cancel₀ r hMρ.ne'
  · rw [hyz]
    exact hs.add_smul_sub_mem hx (hc (mem_ball_iff_norm.2 hzc)) ⟨ht₀.le, ht₁⟩
