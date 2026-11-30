/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Endpoint variation of complex power kernels

On `[1, ∞)`, the interval kernel `(b^s - a^s) / s` has norm at most the length of the
interval if `Re s ≤ 1`. In an explicit formula this pays for rounding endpoints without
introducing a reciprocal of the magnitude of a zero near the origin. For arbitrary positive
endpoints, a logarithmic bound controls small exponents, and a reciprocal bound controls large
ones. When `s.re ≥ 1/2`, the latter gives a bound by four times the upper endpoint power.
-/

public section

namespace Complex

/-- On an interval above one and for `Re s ≤ 1`, the norm of the power difference divided by
`s` is at most the interval length. The bound is uniform as `s` approaches zero. -/
theorem norm_ofReal_cpow_sub_ofReal_cpow_div_le_sub {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b)
    {s : ℂ} (hs : s.re ≤ 1) : ‖((b : ℂ) ^ s - (a : ℂ) ^ s) / s‖ ≤ b - a := by
  by_cases hs₀ : s = 0
  · simp [hs₀, sub_nonneg.mpr hab]
  simp only [sub_div]
  have hderiv (t : ℝ) (ht : t ∈ Set.Icc a b) :
      HasDerivWithinAt (fun x : ℝ ↦ (x : ℂ) ^ s / s) ((t : ℂ) ^ (s - 1)) (Set.Icc a b) t := by
    have ht₀ := zero_lt_one.trans_le (ha.trans ht.1)
    simpa only [mul_div_cancel_left₀ _ hs₀] using
      ((hasDerivAt_ofReal_cpow_const ht₀.ne' hs₀).div_const s).hasDerivWithinAt
  have hnorm (t : ℝ) (ht : t ∈ Set.Ico a b) : ‖(t : ℂ) ^ (s - 1)‖ ≤ 1 := by
    have ht₁ := ha.trans ht.1
    rw [norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans_le ht₁), sub_re, one_re]
    exact Real.rpow_le_one_of_one_le_of_nonpos ht₁ (sub_nonpos.mpr hs)
  simpa only [one_mul] using norm_image_sub_le_of_norm_deriv_le_segment' hderiv hnorm b
    (Set.right_mem_Icc.mpr hab)

/-- For positive real endpoints `a` and `x`, the normalized power difference
`(x ^ z - a ^ z) / z` is bounded by the larger endpoint norm `max (x ^ re z) (a ^ re z)` times
the smaller of the logarithmic distance `|log (x / a)|` and `2 / ‖z‖`. The first bound comes from
`norm_ofReal_cpow_sub_ofReal_cpow_le` at base `x / a`, the second from the two endpoints. -/
theorem norm_cpow_sub_div_le_mul_min (z : ℂ) {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    ‖((x : ℂ) ^ z - (a : ℂ) ^ z) / z‖ ≤
      max (x ^ z.re) (a ^ z.re) * min |Real.log (x / a)| (2 * ‖z‖⁻¹) := by
  wlog hax : a ≤ x generalizing a x
  · have hnorm : ‖((x : ℂ) ^ z - (a : ℂ) ^ z) / z‖ = ‖((a : ℂ) ^ z - (x : ℂ) ^ z) / z‖ := by
      rw [← neg_sub, neg_div, norm_neg]
    have hlog : |Real.log (x / a)| = |Real.log (a / x)| := by
      rw [Real.log_div hx.ne' ha.ne', Real.log_div ha.ne' hx.ne', abs_sub_comm]
    rw [hnorm, hlog, max_comm]
    exact this hx ha (le_of_not_ge hax)
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have hM : 0 ≤ max (x ^ z.re) (a ^ z.re) := (Real.rpow_nonneg hx.le _).trans (le_max_left ..)
  have hz₀ := norm_pos_iff.mpr hz
  rw [mul_min_of_nonneg _ _ hM]
  refine le_min ?_ ?_ <;> rw [norm_div, div_le_iff₀ hz₀]
  · -- Factor out `a ^ z`; the remaining difference has base `x / a ≥ 1`.
    have hxa : 1 ≤ x / a := (one_le_div ha).mpr hax
    have hfactor : (x : ℂ) ^ z - (a : ℂ) ^ z =
        (a : ℂ) ^ z * (((x / a : ℝ) : ℂ) ^ z - ((x / a : ℝ) : ℂ) ^ (0 : ℂ)) := by
      rw [cpow_zero, mul_sub, mul_one, ← ofReal_mul_cpow ha.le, ← ofReal_mul,
        mul_div_cancel₀ x ha.ne']
    have hscale : a ^ z.re * (x / a) ^ max z.re 0 = max (x ^ z.re) (a ^ z.re) := by
      rcases le_total 0 z.re with h₀ | h₀
      · rw [max_eq_left h₀, Real.div_rpow hx.le ha.le, mul_div_cancel₀ _ (by positivity),
          max_eq_left (Real.rpow_le_rpow ha.le hax h₀)]
      · rw [max_eq_right h₀, Real.rpow_zero, mul_one,
          max_eq_right (Real.rpow_le_rpow_of_nonpos ha hax h₀)]
    have h := norm_ofReal_cpow_sub_ofReal_cpow_le hxa (le_max_left z.re 0)
      (by simp : (0 : ℂ).re ≤ max z.re 0)
    rw [sub_zero] at h
    rw [hfactor, norm_mul, norm_cpow_eq_rpow_re_of_pos ha, abs_of_nonneg (Real.log_nonneg hxa),
      ← hscale]
    calc
      _ ≤ a ^ z.re * (Real.log (x / a) * (x / a) ^ max z.re 0 * ‖z‖) := by gcongr
      _ = _ := by ring
  · calc
      _ ≤ ‖(x : ℂ) ^ z‖ + ‖(a : ℂ) ^ z‖ := norm_sub_le ..
      _ ≤ max (x ^ z.re) (a ^ z.re) + max (x ^ z.re) (a ^ z.re) := by
        rw [norm_cpow_eq_rpow_re_of_pos hx, norm_cpow_eq_rpow_re_of_pos ha]
        exact add_le_add (le_max_left ..) (le_max_right ..)
      _ = _ := by rw [mul_assoc, mul_assoc, inv_mul_cancel₀ hz₀.ne']; ring

/-- A capped form of `norm_cpow_sub_div_le_mul_min`: the normalized power difference is at most
the larger endpoint norm times `max 2 |log (x / a)|` times the capped reciprocal `min 1 ‖z‖⁻¹`. -/
theorem norm_cpow_sub_div_le_mul_min_one_inv (z : ℂ) {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    ‖((x : ℂ) ^ z - (a : ℂ) ^ z) / z‖ ≤
      max (x ^ z.re) (a ^ z.re) * max 2 |Real.log (x / a)| * min 1 ‖z‖⁻¹ := by
  have hM : 0 ≤ max (x ^ z.re) (a ^ z.re) := (Real.rpow_nonneg hx.le _).trans (le_max_left ..)
  have hcap : min |Real.log (x / a)| (2 * ‖z‖⁻¹) ≤ max 2 |Real.log (x / a)| * min 1 ‖z‖⁻¹ := by
    rw [mul_min_of_nonneg _ _ ((abs_nonneg _).trans (le_max_right ..)), mul_one]
    exact le_min ((min_le_left ..).trans (le_max_right ..))
      ((min_le_right ..).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)))
  refine (norm_cpow_sub_div_le_mul_min z ha hx).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hcap hM

/-- For `0 ≤ a ≤ x` and `1/2 ≤ re z`, the normalized power difference has norm at most
`4 * x ^ re z`, including the unsubtracted kernel when `a = 0`. -/
theorem norm_cpow_sub_div_le_four_mul_rpow (z : ℂ) (hz : 1 / 2 ≤ z.re) {a x : ℝ}
    (ha : 0 ≤ a) (hax : a ≤ x) :
    ‖((x : ℂ) ^ z - (a : ℂ) ^ z) / z‖ ≤ 4 * x ^ z.re := by
  have hx := ha.trans hax
  have hre : 0 < z.re := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hz
  have hnorm := hz.trans (re_le_norm z)
  rw [norm_div, div_le_iff₀ (hre.trans_le (re_le_norm z))]
  calc
    _ ≤ ‖(x : ℂ) ^ z‖ + ‖(a : ℂ) ^ z‖ := norm_sub_le ..
    _ ≤ x ^ z.re + x ^ z.re := by
      rw [norm_cpow_eq_rpow_re_of_nonneg hx hre.ne', norm_cpow_eq_rpow_re_of_nonneg ha hre.ne']
      exact add_le_add_right (Real.rpow_le_rpow ha hax hre.le) _
    _ ≤ _ := by nlinarith [mul_nonneg (Real.rpow_nonneg hx z.re) (sub_nonneg.mpr hnorm)]

end Complex
