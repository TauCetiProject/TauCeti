/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.GromovHausdorff.Pointed
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Group.Uniform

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
  refine ⟨Subtype.val, isometry_subtypeVal, rfl, ?_⟩
  rw [Subtype.range_val, Real.closedBall_zero_eq_Icc]
  exact Icc_subset_Icc (neg_le_neg hn) hn

/-- Pointing the same intervals at their right endpoints gives the nonnegative half-line. -/
theorem pointedGHConverges_Icc_right :
    atTop.PointedGHConverges (fun n : ℕ => ↥(Icc (-(n : ℝ)) n))
      (fun n => ⟨n, neg_le_self (Nat.cast_nonneg n), le_rfl⟩)
      (Ici (0 : ℝ)) ⟨0, le_rfl⟩ := by
  apply pointedGHConverges_of_isometry
  intro R _
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop R)] with n hn
  refine ⟨fun x => ⟨n - x.val, sub_nonneg.mpr x.property.2⟩, ?_, ?_, fun y hy => ?_⟩
  · exact fun x z => edist_sub_left (n : ℝ) x.val z.val
  · exact Subtype.ext (sub_self _)
  · have hy' : y.val ∈ closedBall (0 : ℝ) R := by
      rw [mem_closedBall, Subtype.dist_eq] at hy
      exact mem_closedBall.mpr hy
    rw [Real.closedBall_zero_eq_Icc] at hy'
    refine ⟨⟨n - y.val, ?_, sub_le_self _ (mem_Ici.mp y.property)⟩,
      Subtype.ext (sub_sub_cancel _ _)⟩
    exact (neg_nonpos.mpr (Nat.cast_nonneg n)).trans (sub_nonneg.mpr (hy'.2.trans hn))

end TauCeti
