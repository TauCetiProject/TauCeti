/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Interval integrals of complex powers

For positive endpoints, the integral of a complex power with exponent `-s` is a
difference of endpoint powers divided by `1 - s` when `s ≠ 1`.

For a complex base `a ≠ 1`, the integral of `w ↦ a ^ w` in the exponent, along the segment from
`c` to `z`, is `(a ^ z - a ^ c) / log a`.

For real `x` and real-valued `g`, taking real parts transfers a limit `L` of the complex
integrals of `t^(x-1) g(t)` over `[0, R]` as `R → ∞` to the limit `Re L` of the real integrals.

## Main results

* `Complex.tendsto_integral_rpow_mul_of_cpow`: real limits from complex power integrals.
* `TauCeti.integral_cpow_neg_of_pos`: the integral of `t ^ (-s)` between positive endpoints.
* `Complex.integral_segment_const_cpow`: the integral of `w ↦ a ^ w` along a segment.

* `Complex.integral_Ioo_cpow`: for `0 < Re μ`, the integral of `s ^ (μ - 1)` over `(0, 1)`
  is `1 / μ`.
-/

public section

namespace TauCeti

/-- The integral of `t ^ (-s)` between positive real endpoints, for `s ≠ 1`. -/
theorem integral_cpow_neg_of_pos {a b : ℝ} {s : ℂ} (ha : 0 < a) (hb : 0 < b) (hs : s ≠ 1) :
    (∫ t in a..b, (t : ℂ) ^ (-s)) =
      ((b : ℂ) ^ (1 - s) - (a : ℂ) ^ (1 - s)) / (1 - s) := by
  have h0 : (0 : ℝ) ∉ Set.uIcc a b := fun h ↦ (lt_min ha hb).not_ge h.1
  rw [integral_cpow (Or.inr ⟨neg_injective.ne hs, h0⟩), neg_add_eq_sub]

end TauCeti

namespace Complex

/-- For `0 < Re μ`, the integral of `s ^ (μ - 1)` over `(0, 1)` is `1 / μ`. -/
theorem integral_Ioo_cpow (μ : ℂ) (hμ : 0 < μ.re) :
    (∫ s in Set.Ioo (0 : ℝ) 1, (s : ℂ) ^ (μ - 1)) = 1 / μ := by
  have hμ0 : μ ≠ 0 := by rintro rfl; simp at hμ
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one,
    integral_cpow (Or.inl (by simp; linarith))]
  simp [zero_cpow hμ0]

/-- For `a ≠ 1`, the integral of `w ↦ a ^ w` along the segment from `c` to `z` is
`(a ^ z - a ^ c) / log a`. At `a = 0` both sides are `0`. -/
theorem integral_segment_const_cpow (c z : ℂ) {a : ℂ} (ha : a ≠ 1) :
    ∫ s in (0 : ℝ)..1, a ^ (c + s * (z - c)) * (z - c) = (a ^ z - a ^ c) / log a := by
  rcases eq_or_ne z c with rfl | hzc
  · simp
  have hzc' : z - c ≠ 0 := sub_ne_zero.2 hzc
  rcases eq_or_ne a 0 with rfl | ha0
  · -- both sides vanish: `0 ^ w = 0` for `w ≠ 0`, and `log 0 = 0`
    rw [log_zero, div_zero]
    refine (intervalIntegral.integral_congr_ae ?_).trans intervalIntegral.integral_zero
    have hsub : {s : ℝ | c + s * (z - c) = 0}.Subsingleton := fun s hs r hr ↦ by
      rw [Set.mem_ofPred_eq] at hs hr
      exact ofReal_injective (mul_right_cancel₀ hzc' (add_left_cancel (hs.trans hr.symm)))
    filter_upwards [hsub.countable.ae_notMem MeasureTheory.volume] with s hs _
    rw [zero_cpow hs, zero_mul]
  have hlog : log a ≠ 0 := fun h ↦ ha (by rw [← exp_log ha0, h, exp_zero])
  have h (s : ℝ) : a ^ (c + s * (z - c)) = a ^ c * exp (log a * (z - c) * s) := by
    rw [cpow_add _ _ ha0, cpow_def_of_ne_zero ha0 (s * (z - c))]
    congr 2
    ring
  have h1 : a ^ z = a ^ c * exp (log a * (z - c)) := by simpa using h 1
  simp_rw [h]
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
    integral_exp_mul_complex (mul_ne_zero hlog hzc'), h1, ofReal_one, ofReal_zero, mul_one,
    mul_zero, exp_zero]
  field_simp

open Set Filter
open scoped Topology

/-- A limit of the complex integrals `∫₀^R t^(x-1) g t dt` at a real exponent `x` gives the limit
of the real integrals, with the real part of the limit. -/
theorem tendsto_integral_rpow_mul_of_cpow {x : ℝ} {g : ℝ → ℝ} {L : ℂ}
    (h : Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..R, (t : ℂ) ^ ((x : ℂ) - 1) * g t) atTop (𝓝 L)) :
    Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..R, t ^ (x - 1) * g t) atTop (𝓝 L.re) := by
  refine ((continuous_re.tendsto L).comp h).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with R hR
  have hc : ∫ t in (0 : ℝ)..R, (t : ℂ) ^ ((x : ℂ) - 1) * g t =
      ∫ t in (0 : ℝ)..R, ((t ^ (x - 1) * g t : ℝ) : ℂ) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hR] at ht
    simp only [ofReal_mul, ofReal_cpow ht.1, ofReal_sub, ofReal_one]
  rw [Function.comp_apply, hc, intervalIntegral.integral_ofReal, ofReal_re]

end Complex
