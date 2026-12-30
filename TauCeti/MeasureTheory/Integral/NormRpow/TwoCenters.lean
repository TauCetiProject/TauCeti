/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Asymptotics
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Powers of the distances to two points

This file bounds the product of the powers `‖p - r‖ ^ (-e)` and `‖p - s‖ ^ (-e)` of the distances to
two different points of a normed group by their sum, with the factor `‖p‖ ^ (-e)`. On the line it
also treats the integrability at `r` and at infinity of `t ^ a * |t - r| ^ b`. Together they give an
integrable bound of a product of three such powers on a half-line `(c, ∞)`, `c > 0`.

## Main results

* `TauCeti.exists_norm_sub_rpow_neg_mul_norm_sub_rpow_neg_le`: the bound of the product by the sum.
* `TauCeti.integrableOn_rpow_mul_abs_sub_rpow_Ioi`: integrability of `t ^ a * |t - r| ^ b` on
  `(c, ∞)`, for `b > -1` and `a + b < -1`.
-/

public section

open Asymptotics Filter MeasureTheory Set
open scoped Topology

namespace TauCeti

/-- Close to `r` or to `s`, only one of the two powers is large: for `r ≠ s` and `e ≥ 0`, the
product `‖p - r‖ ^ (-e) * ‖p - s‖ ^ (-e)` is at most a constant times `‖p‖ ^ (-e)` times the sum of
the two factors, for all `p ≠ 0`. -/
theorem exists_norm_sub_rpow_neg_mul_norm_sub_rpow_neg_le {E : Type*} [NormedAddCommGroup E]
    {r s : E} (hrs : r ≠ s) {e : ℝ} (he : 0 ≤ e) :
    ∃ C, ∀ p : E, p ≠ 0 →
      ‖p - r‖ ^ (-e) * ‖p - s‖ ^ (-e) ≤ C * ‖p‖ ^ (-e) * (‖p - r‖ ^ (-e) + ‖p - s‖ ^ (-e)) := by
  have hD : 0 < ‖r - s‖ := norm_pos_iff.2 (sub_ne_zero.2 hrs)
  set c := ‖r - s‖ / (‖r - s‖ + 2 * ‖r‖) with hc
  have hc0 : 0 < c := by positivity
  refine ⟨c ^ (-e), fun p hp ↦ ?_⟩
  have hp0 : 0 < ‖p‖ := norm_pos_iff.2 hp
  have key {x : ℝ} (hx : c * ‖p‖ ≤ x) : x ^ (-e) ≤ c ^ (-e) * ‖p‖ ^ (-e) := by
    rw [← Real.mul_rpow hc0.le hp0.le]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hx (neg_nonpos.2 he)
  have hmax : c * ‖p‖ ≤ max ‖p - r‖ ‖p - s‖ := by
    have h1 : ‖r - s‖ ≤ 2 * max ‖p - r‖ ‖p - s‖ := by
      linarith [norm_sub_rev p r ▸ norm_sub_le_norm_sub_add_norm_sub r p s,
        le_max_left ‖p - r‖ ‖p - s‖, le_max_right ‖p - r‖ ‖p - s‖]
    have h2 : ‖p‖ ≤ max ‖p - r‖ ‖p - s‖ + ‖r‖ := by
      linarith [norm_le_norm_sub_add p r, le_max_left ‖p - r‖ ‖p - s‖]
    rw [hc, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h2 hD.le, mul_le_mul_of_nonneg_right h1 (norm_nonneg r)]
  have hA : 0 ≤ ‖p - r‖ ^ (-e) := by positivity
  have hB : 0 ≤ ‖p - s‖ ^ (-e) := by positivity
  rw [mul_add]
  rcases le_max_iff.1 hmax with h | h
  · exact (mul_le_mul_of_nonneg_right (key h) hB).trans (le_add_of_nonneg_left (by positivity))
  · rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (key h) hA).trans (le_add_of_nonneg_right (by positivity))

/-- For `b > -1` and `a + b < -1`, the function `t ↦ t ^ a * |t - r| ^ b` is integrable on
`(c, ∞)`, for every `c > 0` and every real `r`. -/
theorem integrableOn_rpow_mul_abs_sub_rpow_Ioi {a b c : ℝ} (hb : -1 < b) (hab : a + b < -1)
    (hc : 0 < c) (r : ℝ) :
    IntegrableOn (fun t : ℝ ↦ t ^ a * |t - r| ^ b) (Ioi c) := by
  have hloc : LocallyIntegrableOn (fun t : ℝ ↦ t ^ a * |t - r| ^ b) (Ici c) := by
    have h : LocallyIntegrable fun t : ℝ ↦ |t - r| ^ b := by
      simpa only [Real.norm_eq_abs, abs_sub_comm r] using
        locallyIntegrable_norm_sub_rpow (mu := volume) (E := ℝ) (s := b) (by simpa using hb) r
    exact (h.locallyIntegrableOn _).continuousOn_mul
      (fun t ht ↦ (Real.continuousAt_rpow_const t a
        (.inl (hc.trans_le ht).ne')).continuousWithinAt) isClosed_Ici.isLocallyClosed
  have hequiv : (fun t : ℝ ↦ |t - r|) ~[atTop] fun t ↦ t := by
    refine (IsEquivalent.refl.sub_isLittleO (isLittleO_const_id_atTop r)).congr_left ?_
    filter_upwards [eventually_ge_atTop r] with t ht
    simp [abs_of_nonneg (sub_nonneg.2 ht)]
  have hO : (fun t : ℝ ↦ t ^ a * |t - r| ^ b) =O[atTop] fun t : ℝ ↦ t ^ (a + b) := by
    refine ((isBigO_refl (fun t : ℝ ↦ t ^ a) atTop).mul
      (IsTheta.rpow (r := b) (.of_forall fun t ↦ abs_nonneg _) (eventually_ge_atTop 0)
        hequiv.isTheta).isBigO).congr' .rfl ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    exact (Real.rpow_add ht a b).symm
  exact (hloc.integrableOn_of_isBigO_atTop hO
    ⟨Ioi 1, Ioi_mem_atTop 1, integrableOn_Ioi_rpow_of_lt hab one_pos⟩).mono_set Ioi_subset_Ici_self

end TauCeti
