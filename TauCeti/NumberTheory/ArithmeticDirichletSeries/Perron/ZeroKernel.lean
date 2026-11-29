/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Bounds for the zero kernel in a truncated Perron formula

The kernel `(x^z - a^z) / z` is bounded both by integrating the difference before
estimating and by bounding the two endpoints separately. The integral bound is useful
for zeros near zero, while the endpoint bound costs no logarithm for zeros to the
right of `1/2`. This split is used in the proof of Linnik's theorem; see
Iwaniec–Kowalski, *Analytic Number Theory*, Chapter 18.
-/

public section

namespace Complex

/-- The normalized power difference on `[a, x]` is bounded by the maximal endpoint norm
of the power times the smaller of the logarithmic interval length and `2 / ‖z‖`. -/
theorem norm_cpow_sub_div_le_mul_min {a x : ℝ} (ha : 0 < a) (hax : a ≤ x) {z : ℂ} :
    ‖((x : ℂ) ^ z - (a : ℂ) ^ z) / z‖ ≤
      max (x ^ z.re) (a ^ z.re) * min (Real.log (x / a)) (2 * ‖z‖⁻¹) := by
  have hx := ha.trans_le hax
  have hpow t (hat : a ≤ t) (htx : t ≤ x) : t ^ z.re ≤ max (x ^ z.re) (a ^ z.re) := by
    by_cases hz : 0 ≤ z.re
    · exact (Real.rpow_le_rpow (ha.trans_le hat).le htx hz).trans (le_max_left _ _)
    · exact (Real.rpow_le_rpow_of_nonpos ha hat (le_of_not_ge hz)).trans (le_max_right _ _)
  rw [mul_min_of_nonneg _ _ ((Real.rpow_nonneg hx.le _).trans (le_max_left _ _))]
  refine le_min ?_ ?_
  · by_cases hz₀ : z = 0
    · simp only [hz₀, div_zero, norm_zero, zero_re, Real.rpow_zero, max_self, one_mul]
      exact Real.log_nonneg ((le_div_iff₀ ha).mpr (by simpa using hax))
    have ha₀ : (0 : ℝ) ∉ Set.uIcc a x := by simp [Set.uIcc_of_le hax, ha.not_ge]
    have hkernel := integral_cpow (a := a) (b := x) (r := z - 1) <|
      Or.inr ⟨by simpa using hz₀, ha₀⟩
    rw [sub_add_cancel] at hkernel
    rw [← hkernel, ← integral_inv ha₀, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.norm_integral_le_of_norm_le hax
      (Filter.Eventually.of_forall fun t ht ↦ ?_) ?_
    · have ht₀ := ha.trans ht.1
      rw [norm_cpow_eq_rpow_re_of_pos ht₀, sub_re, one_re, Real.rpow_sub_one ht₀.ne',
        div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (hpow t ht.1.le ht.2) (inv_nonneg.mpr ht₀.le)
    · exact (intervalIntegral.intervalIntegrable_inv (f := id)
        (fun _ h ↦ ne_of_mem_of_not_mem h ha₀) continuousOn_id).const_mul _
  · rw [norm_div, div_eq_mul_inv, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr (norm_nonneg _))
    calc
      _ ≤ ‖(x : ℂ) ^ z‖ + ‖(a : ℂ) ^ z‖ := norm_sub_le _ _
      _ ≤ max (x ^ z.re) (a ^ z.re) + max (x ^ z.re) (a ^ z.re) := by
        rw [norm_cpow_eq_rpow_re_of_pos hx, norm_cpow_eq_rpow_re_of_pos ha]
        exact add_le_add (le_max_left _ _) (le_max_right _ _)
      _ = _ := by ring

end Complex

namespace TauCeti

open Finset Real

/-- Split the finite Perron zero sum at real part `1/2`. The low zeros cost a capped
reciprocal weight and a logarithm, while the high zeros cost only `4 * x ^ ρ.re` each.
Both sums count multiplicity. -/
theorem sum_norm_perron_zero_terms_le_of_split (S : Finset ℂ) (m : ℂ → ℕ)
    {a x : ℝ} (ha : 1 ≤ a) (hax : a ≤ x) :
    (∑ ρ ∈ S, (m ρ : ℝ) * ‖((x : ℂ) ^ ρ - (a : ℂ) ^ ρ) / ρ‖) ≤
      2 * √x * max 1 (log x) *
        (∑ ρ ∈ S.filter (fun ρ ↦ ρ.re < 1 / 2), (m ρ : ℝ) * min 1 ‖ρ‖⁻¹) +
      4 * ∑ ρ ∈ S.filter (fun ρ ↦ 1 / 2 ≤ ρ.re), (m ρ : ℝ) * x ^ ρ.re := by
  have ha₀ := zero_lt_one.trans_le ha
  have hx := ha.trans hax
  have hlog : log (x / a) ≤ log x :=
    log_le_log (by positivity : 0 < x / a) (div_le_self (by linarith) ha)
  rw [← sum_filter_add_sum_filter_not S (fun ρ : ℂ ↦ ρ.re < 1 / 2), mul_sum, mul_sum]
  simp only [not_lt]
  apply add_le_add <;> apply sum_le_sum <;> intro ρ hρ
  · have hlt := (mem_filter.mp hρ).2
    have hcap : min (log (x / a)) (2 * ‖ρ‖⁻¹) ≤ 2 * max 1 (log x) * min 1 ‖ρ‖⁻¹ := by
      rw [mul_min_of_nonneg _ _ (by positivity), mul_one]
      refine le_min ((min_le_left _ _).trans ?_) ((min_le_right _ _).trans ?_)
      · linarith [le_max_left 1 (log x), le_max_right 1 (log x)]
      · have hm : 1 ≤ max 1 (log x) := le_max_left _ _
        nlinarith [mul_nonneg (sub_nonneg.mpr hm) (inv_nonneg.mpr (norm_nonneg ρ))]
    have hpow : max (x ^ ρ.re) (a ^ ρ.re) ≤ √x := by
      rw [sqrt_eq_rpow]
      exact max_le (rpow_le_rpow_of_exponent_le hx hlt.le)
        ((rpow_le_rpow_of_exponent_le ha hlt.le).trans (rpow_le_rpow ha₀.le hax (by norm_num)))
    have h := Complex.norm_cpow_sub_div_le_mul_min (z := ρ) ha₀ hax
    calc
      _ ≤ (m ρ : ℝ) * (√x * (2 * max 1 (log x) * min 1 ‖ρ‖⁻¹)) := by
        gcongr
        exact h.trans (mul_le_mul hpow hcap (le_min (log_nonneg (by
          exact (le_div_iff₀ ha₀).mpr (by simpa using hax))) (by positivity)) (sqrt_nonneg _))
      _ = _ := by ring
  · have hge := (mem_filter.mp hρ).2
    have hnorm := hge.trans (Complex.re_le_norm ρ)
    have hinv : ‖ρ‖⁻¹ ≤ 2 := (inv_le_comm₀ (by linarith) two_pos).2 (by simpa using hnorm)
    have h := Complex.norm_cpow_sub_div_le_mul_min (z := ρ) ha₀ hax
    rw [max_eq_left (rpow_le_rpow ha₀.le hax (by linarith))] at h
    calc
      _ ≤ (m ρ : ℝ) * (x ^ ρ.re * (2 * 2)) := by
        gcongr
        exact h.trans (by
          gcongr
          exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_left hinv zero_le_two))
      _ = _ := by ring

end TauCeti
