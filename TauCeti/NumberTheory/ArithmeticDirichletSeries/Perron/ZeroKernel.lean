/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Bounds for the zero kernel in a truncated Perron formula

A zero `ρ` contributes the kernel `(x^ρ - a^ρ) / ρ` to a truncated Perron formula on `[a, x]`.
For zeros with real part below `1/2`, the logarithmic bound
`Complex.norm_cpow_sub_div_le_mul_min` gives at most `2 √x max 1 (log x)` times the capped
reciprocal `min 1 ‖ρ‖⁻¹`; this stays bounded for zeros near the origin. For zeros with real part
at least `1/2`, the endpoint bound gives `4 x^(re ρ)` with no logarithm. The logarithm-free
sum includes the zeros on the line `re ρ = 1/2`. This split is used in the proof of Linnik's
theorem; see Iwaniec–Kowalski, *Analytic Number Theory*, Chapter 18.
-/

public section

open Real

namespace Complex

/-- For `1 ≤ a ≤ x` and `re ρ ≤ 1/2`, the Perron zero kernel has norm at most
`2 √x max 1 (log x)` times the capped reciprocal `min 1 ‖ρ‖⁻¹`. -/
theorem norm_cpow_sub_div_le_sqrt_mul_min_one_inv (ρ : ℂ) (hρ : ρ.re ≤ 1 / 2) {a x : ℝ}
    (ha : 1 ≤ a) (hax : a ≤ x) :
    ‖((x : ℂ) ^ ρ - (a : ℂ) ^ ρ) / ρ‖ ≤ 2 * √x * max 1 (Real.log x) * min 1 ‖ρ‖⁻¹ := by
  have ha₀ := zero_lt_one.trans_le ha
  have hx := ha.trans hax
  have hxa : 1 ≤ x / a := (one_le_div ha₀).mpr hax
  have hpow : max (x ^ ρ.re) (a ^ ρ.re) ≤ √x := by
    rw [Real.sqrt_eq_rpow]
    exact max_le (rpow_le_rpow_of_exponent_le hx hρ)
      ((rpow_le_rpow_of_exponent_le ha hρ).trans (rpow_le_rpow ha₀.le hax (by norm_num)))
  have hlog : max 2 |Real.log (x / a)| ≤ 2 * max 1 (Real.log x) := by
    rw [abs_of_nonneg (Real.log_nonneg hxa)]
    have h : Real.log (x / a) ≤ Real.log x :=
      Real.log_le_log (by positivity) (div_le_self (by linarith) ha)
    exact max_le (by linarith [le_max_left 1 (Real.log x)])
      (by linarith [le_max_left 1 (Real.log x), le_max_right 1 (Real.log x)])
  calc
    _ ≤ max (x ^ ρ.re) (a ^ ρ.re) * max 2 |Real.log (x / a)| * min 1 ‖ρ‖⁻¹ :=
      norm_cpow_sub_div_le_mul_min_one_inv ρ ha₀ (ha₀.trans_le hax)
    _ ≤ √x * (2 * max 1 (Real.log x)) * min 1 ‖ρ‖⁻¹ := by gcongr
    _ = _ := by ring

/-- For `0 < a ≤ x` and `1/2 ≤ re ρ`, the Perron zero kernel has norm at most `4 x ^ re ρ`. -/
theorem norm_cpow_sub_div_le_four_mul_rpow (ρ : ℂ) (hρ : 1 / 2 ≤ ρ.re) {a x : ℝ}
    (ha : 0 < a) (hax : a ≤ x) :
    ‖((x : ℂ) ^ ρ - (a : ℂ) ^ ρ) / ρ‖ ≤ 4 * x ^ ρ.re := by
  have hnorm : 1 / 2 ≤ ‖ρ‖ := hρ.trans (re_le_norm ρ)
  have hinv : ‖ρ‖⁻¹ ≤ 2 := (inv_le_comm₀ (by linarith) two_pos).2 (by simpa using hnorm)
  have hmax : max (x ^ ρ.re) (a ^ ρ.re) = x ^ ρ.re :=
    max_eq_left (rpow_le_rpow ha.le hax (by linarith))
  calc
    _ ≤ max (x ^ ρ.re) (a ^ ρ.re) * min |Real.log (x / a)| (2 * ‖ρ‖⁻¹) :=
      norm_cpow_sub_div_le_mul_min ρ ha (ha.trans_le hax)
    _ ≤ x ^ ρ.re * (2 * 2) := by
      rw [hmax]
      exact mul_le_mul_of_nonneg_left
        ((min_le_right ..).trans (mul_le_mul_of_nonneg_left hinv zero_le_two))
        (rpow_nonneg (ha.le.trans hax) _)
    _ = _ := by ring

end Complex

namespace Finset

/-- Split the finite Perron zero sum at real part `1/2`, counting multiplicity. Each zero with
real part below `1/2` contributes its capped reciprocal weight `min 1 ‖ρ‖⁻¹` times
`2 * √x * max 1 (log x)`; each zero with real part at least `1/2` contributes `4 * x ^ ρ.re`. -/
theorem sum_norm_perron_zero_terms_le_split (S : Finset ℂ) (m : ℂ → ℕ)
    {a x : ℝ} (ha : 1 ≤ a) (hax : a ≤ x) :
    (∑ ρ ∈ S, (m ρ : ℝ) * ‖((x : ℂ) ^ ρ - (a : ℂ) ^ ρ) / ρ‖) ≤
      2 * √x * max 1 (log x) *
        (∑ ρ ∈ S.filter (fun ρ ↦ ρ.re < 1 / 2), (m ρ : ℝ) * min 1 ‖ρ‖⁻¹) +
      4 * ∑ ρ ∈ S.filter (fun ρ ↦ 1 / 2 ≤ ρ.re), (m ρ : ℝ) * x ^ ρ.re := by
  rw [← sum_filter_add_sum_filter_not S (fun ρ : ℂ ↦ ρ.re < 1 / 2), mul_sum, mul_sum]
  simp only [not_lt]
  apply add_le_add <;> refine sum_le_sum fun ρ hρ ↦ ?_
  · have h := Complex.norm_cpow_sub_div_le_sqrt_mul_min_one_inv ρ (mem_filter.mp hρ).2.le ha hax
    calc
      _ ≤ (m ρ : ℝ) * (2 * √x * max 1 (log x) * min 1 ‖ρ‖⁻¹) := by gcongr
      _ = _ := by ring
  · have h := Complex.norm_cpow_sub_div_le_four_mul_rpow ρ (mem_filter.mp hρ).2
      (zero_lt_one.trans_le ha) hax
    calc
      _ ≤ (m ρ : ℝ) * (4 * x ^ ρ.re) := by gcongr
      _ = _ := by ring

end Finset
