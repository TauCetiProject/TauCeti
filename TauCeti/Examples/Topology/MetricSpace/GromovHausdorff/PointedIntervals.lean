/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.GromovHausdorff.Pointed
import Mathlib.Tactic.Linarith

/-!
# Two pointed limits of expanding real intervals

The intervals `[-n, n]` exhaust the real line when viewed from the origin.
Viewed from the right endpoint, reflection and translation identify them with
`[0, 2n]` in the nonnegative half-line.
-/

public section

open Filter Metric Set

namespace TauCeti

/-- Pointing the expanding intervals at their centers gives the whole line. -/
theorem pointedGHConverges_Icc_center :
    atTop.PointedGHConverges (fun n : ℕ => ↥(Icc (-(n : ℝ)) n))
      (fun n => ⟨0, neg_nonpos.mpr (Nat.cast_nonneg n), Nat.cast_nonneg n⟩) ℝ 0 := by
  apply pointedGHConverges_of_isometry
  intro R _
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop R)] with n hn
  refine ⟨Subtype.val, isometry_subtypeVal, rfl, fun y hy => ?_⟩
  rw [mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hy
  exact ⟨⟨y, (neg_le_neg hn).trans hy.1, hy.2.trans hn⟩, rfl⟩

/-- Pointing the same intervals at their right endpoints gives the nonnegative half-line. -/
theorem pointedGHConverges_Icc_right :
    atTop.PointedGHConverges (fun n : ℕ => ↥(Icc (-(n : ℝ)) n))
      (fun n => ⟨n, neg_le_self (Nat.cast_nonneg n), le_rfl⟩)
      (Ici (0 : ℝ)) ⟨0, le_rfl⟩ := by
  apply pointedGHConverges_of_isometry
  intro R hR
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop R)] with n hn
  refine ⟨fun x => ⟨n - x.val, sub_nonneg.mpr x.property.2⟩, ?_, ?_, fun y hy => ?_⟩
  · apply Isometry.of_dist_eq
    intro x z
    change dist ((n : ℝ) - x.val) (n - z.val) = dist x.val z.val
    rw [Real.dist_eq, Real.dist_eq, sub_sub_sub_cancel_left, abs_sub_comm]
  · exact Subtype.ext (sub_self _)
  · change dist y.val (0 : ℝ) ≤ R at hy
    rw [Real.dist_eq, sub_zero, abs_of_nonneg y.property] at hy
    exact ⟨⟨n - y.val, by constructor <;> linarith [show 0 ≤ y.val from y.property]⟩,
      Subtype.ext (sub_sub_cancel _ _)⟩

end TauCeti
