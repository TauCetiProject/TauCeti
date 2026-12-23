/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Constructions.UnitInterval

/-!
# The distance between two uniform points of the unit interval

For Lebesgue measure on `[0, 1]`, this file computes the measure of the points at distance more than
`t` from a given point (`unitInterval.volume_setOf_lt_dist`), and the measure of the pairs of points
at distance more than `t` from each other (`unitInterval.volume_prod_setOf_lt_dist`). The second is
`(1 - t) ^ 2` for `0 ≤ t ≤ 1` and `0` for `t ≥ 1`, so the distance between two independent uniform
points has density `2 * (1 - t)` on `[0, 1]`.
-/

public section

open MeasureTheory Set

namespace unitInterval

/-- For `t ≥ 0`, the points of `[0, 1]` at distance more than `t` from `u` form two intervals, one
on each side of `u`, of lengths `u - t` and `1 - u - t` when these are positive. -/
theorem volume_setOf_lt_dist (u : I) {t : ℝ} (ht : 0 ≤ t) :
    volume {v : I | t < dist u v} = ENNReal.ofReal (u - t) + ENNReal.ofReal (1 - u - t) := by
  have h : ((↑) '' {v : I | t < dist u v} : Set ℝ) = Ico 0 (u - t : ℝ) ∪ Ioc (u + t : ℝ) 1 := by
    ext v
    simp only [mem_image, mem_ofPred_eq, Subtype.dist_eq, Real.dist_eq, lt_abs, mem_union, mem_Ico,
      mem_Ioc, Subtype.exists, exists_and_right, exists_eq_right, mem_Icc]
    grind [u.property.1, u.property.2]
  have hd : Disjoint (Ico 0 (u - t : ℝ)) (Ioc (u + t : ℝ) 1) :=
    Set.disjoint_left.2 fun v hv hv' ↦ by linarith [hv.2, hv'.1]
  rw [volume_apply, h, measure_union hd measurableSet_Ioc, Real.volume_Ico, Real.volume_Ioc,
    sub_zero, sub_sub]

/-- For `t ≥ 0`, the pairs of points of `[0, 1]` at distance more than `t` have measure
`(1 - t) ^ 2` if `t ≤ 1`, and `0` if `t ≥ 1`. -/
theorem volume_prod_setOf_lt_dist {t : ℝ} (ht : 0 ≤ t) :
    volume {p : I × I | t < dist p.1 p.2} = ENNReal.ofReal (1 - t) ^ 2 := by
  rcases lt_or_ge 1 t with ht' | ht'
  · have : {p : I × I | t < dist p.1 p.2} = ∅ := eq_empty_of_forall_notMem fun p hp ↦
      absurd (hp.trans_le (Real.dist_le_of_mem_Icc_01 p.1.property p.2.property)) ht'.not_gt
    simp [this, ENNReal.ofReal_of_nonpos (sub_nonpos.2 ht'.le)]
  have hc : Continuous fun u : ℝ ↦ max (u - t) 0 := by fun_prop
  have hc' : Continuous fun u : ℝ ↦ max (1 - u - t) 0 := by fun_prop
  -- the integrand vanishes on `[0, t]`
  have hint : ∫ u in (0 : ℝ)..1, max (u - t) 0 = (1 - t) ^ 2 / 2 := by
    have h₁ : ∫ u in (0 : ℝ)..t, max (u - t) 0 = ∫ _ in (0 : ℝ)..t, (0 : ℝ) :=
      intervalIntegral.integral_congr fun u hu ↦
        max_eq_right (sub_nonpos.2 (uIcc_of_le ht ▸ hu).2)
    have h₂ : ∫ u in t..1, max (u - t) 0 = ∫ u in t..1, (u - t) :=
      intervalIntegral.integral_congr fun u hu ↦
        max_eq_left (sub_nonneg.2 (uIcc_of_le ht' ▸ hu).1)
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 t)
      (hc.intervalIntegrable t 1), h₁, h₂, intervalIntegral.integral_zero,
      intervalIntegral.integral_comp_sub_right (fun u ↦ u), integral_id]
    ring
  calc volume {p : I × I | t < dist p.1 p.2}
      = ∫⁻ u : I, ENNReal.ofReal (max (u - t : ℝ) 0 + max (1 - u - t : ℝ) 0) := by
        rw [Measure.volume_eq_prod,
          Measure.prod_apply (isOpen_lt continuous_const continuous_dist).measurableSet]
        refine lintegral_congr fun u ↦ (volume_setOf_lt_dist u ht).trans ?_
        rw [ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _)]
        simp [ENNReal.ofReal_max]
    _ = ENNReal.ofReal (∫ u : I, (max (u - t : ℝ) 0 + max (1 - u - t : ℝ) 0)) := by
        refine (ofReal_integral_eq_lintegral_ofReal ?_ (.of_forall fun u ↦ by positivity)).symm
        exact (hc.add hc').comp continuous_subtypeVal |>.integrable_of_hasCompactSupport
          (.of_compactSpace _)
    _ = ENNReal.ofReal (∫ u in (0 : ℝ)..1, (max (u - t) 0 + max (1 - u - t) 0)) := by
        rw [TauCeti.intervalIntegral_eq_integral_unitInterval]
    _ = ENNReal.ofReal (1 - t) ^ 2 := by
        rw [← ENNReal.ofReal_pow (sub_nonneg.2 ht'),
          intervalIntegral.integral_add (hc.intervalIntegrable _ _) (hc'.intervalIntegrable _ _),
          intervalIntegral.integral_comp_sub_left (fun u ↦ max (u - t) 0) 1, sub_self, sub_zero,
          hint, add_halves]

end unitInterval
