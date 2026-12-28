/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.ExpIntegral.Ei
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Log
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Tactic
import TauCeti.Analysis.SpecialFunctions.Exp.ExpIntegralSeries
import TauCeti.NumberTheory.Harmonic.EulerMascheroni

/-!
# Numerical enclosures and the real zero of the exponential integral `Ei`

The exponential integral `Ei(x) = γ + ln |x| + ∑_{n ≥ 1} xⁿ/(n n!)` has exactly one real zero `x₀`,
and it is positive. This file proves this and the ten-digit enclosures
`0.3725074107 < x₀ < 0.3725074108` (DLMF 6.13.1) and `1.8951178163 < Ei(1) < 1.8951178164`. Hence
`Ei` is negative on `(−∞, 0)` and on `(0, x₀)` and positive on `(x₀, ∞)`. The value `Ei(0) = γ` is
junk and is not `0`, so the statements about zeros need no hypothesis `x ≠ 0`.

The enclosures evaluate partial sums of the series with twelve decimals of Euler's constant
(`TauCeti.eulerMascheroniConstant_gt_d12`, `TauCeti.eulerMascheroniConstant_lt_d12`) and interval
arithmetic for the logarithm. The value `li(2) = Ei(ln 2)` is enclosed in
`TauCeti.Real.li_two_gt_d10` and `TauCeti.Real.li_two_lt_d10`.

## Main results

* `TauCeti.Real.expIntegralEi_one_gt_d10`, `TauCeti.Real.expIntegralEi_one_lt_d10`:
  `1.8951178163 < Ei(1) < 1.8951178164`.
* `TauCeti.Real.existsUnique_expIntegralEi_eq_zero`: `Ei` has exactly one positive zero.
* `TauCeti.Real.mem_Ioo_of_expIntegralEi_eq_zero`: every real zero of `Ei` lies in
  `(0.3725074107, 0.3725074108)`.
* `TauCeti.Real.expIntegralEi_neg_of_le`, `TauCeti.Real.expIntegralEi_pos_of_le`: `Ei(x) < 0` for
  `x ≤ 0.3725074107`, `x ≠ 0`, and `Ei(x) > 0` for `x ≥ 0.3725074108`.

## References

* NIST *Digital Library of Mathematical Functions*, §§6.2(i), 6.6 and 6.13,
  <https://dlmf.nist.gov/6.13>.
-/

public section

open Set
open scoped Nat

namespace TauCeti.Real

/-! ### The value `Ei(1)` -/

/-- A decimal lower bound for `Ei(1)`: `1.8951178163 < Ei(1)`. -/
theorem expIntegralEi_one_gt_d10 : 1.8951178163 < expIntegralEi 1 := by
  have hsum : 1.3179021514543 <
      ∑' n : ℕ, (1 : ℝ) ^ (n + 1) / (((n : ℝ) + 1) * ((n + 1)! : ℝ)) :=
    lt_of_lt_of_le (by norm_num [Finset.sum_range_succ, Nat.factorial])
      (sum_range_le_tsum_pow_div_mul_factorial zero_le_one 14)
  rw [expIntegralEi_eq_add_tsum, abs_one, Real.log_one]
  linarith [eulerMascheroniConstant_gt_d12]

/-- A decimal upper bound for `Ei(1)`: `Ei(1) < 1.8951178164`. -/
theorem expIntegralEi_one_lt_d10 : expIntegralEi 1 < 1.8951178164 := by
  have hsum : ∑' n : ℕ, (1 : ℝ) ^ (n + 1) / (((n : ℝ) + 1) * ((n + 1)! : ℝ)) <
      1.3179021514545 :=
    (tsum_pow_div_mul_factorial_le_sum_range_add zero_le_one (N := 14) (by norm_num)).trans_lt
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  rw [expIntegralEi_eq_add_tsum, abs_one, Real.log_one]
  linarith [eulerMascheroniConstant_lt_d12]

/-! ### The real zero -/

private theorem expIntegralEi_lower_endpoint_neg : expIntegralEi 0.3725074107 < 0 := by
  have hlog : Real.log 0.3725074107 < -0.98749834686 := by
    dyadic_interval +kernel [prec := 60]
  have hsum : ∑' n : ℕ, (0.3725074107 : ℝ) ^ (n + 1) / (((n : ℝ) + 1) * ((n + 1)! : ℝ)) <
      0.41028268165 :=
    (tsum_pow_div_mul_factorial_le_sum_range_add (by norm_num) (N := 9) (by norm_num)).trans_lt
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  rw [expIntegralEi_eq_add_tsum, abs_of_pos (by norm_num)]
  linarith [eulerMascheroniConstant_lt_d12]

private theorem expIntegralEi_upper_endpoint_pos : 0 < expIntegralEi 0.3725074108 := by
  have hlog : -0.9874983466 < Real.log 0.3725074108 := by
    dyadic_interval +kernel [prec := 60]
  have hsum : 0.41028268176 <
      ∑' n : ℕ, (0.3725074108 : ℝ) ^ (n + 1) / (((n : ℝ) + 1) * ((n + 1)! : ℝ)) :=
    lt_of_lt_of_le (by norm_num [Finset.sum_range_succ, Nat.factorial])
      (sum_range_le_tsum_pow_div_mul_factorial (by norm_num) 9)
  rw [expIntegralEi_eq_add_tsum, abs_of_pos (by norm_num)]
  linarith [eulerMascheroniConstant_gt_d12]

/-- `Ei(x) < 0` for `x ≤ 0.3725074107`, `x ≠ 0`. (`Ei(0) = γ > 0` is a junk value.) -/
theorem expIntegralEi_neg_of_le {x : ℝ} (hx0 : x ≠ 0) (hx : x ≤ 0.3725074107) :
    expIntegralEi x < 0 := by
  rcases hx0.lt_or_gt with h | h
  · exact expIntegralEi_neg_of_neg h
  · exact (strictMonoOn_expIntegralEi.monotoneOn h (h.trans_le hx) hx).trans_lt
      expIntegralEi_lower_endpoint_neg

/-- `Ei(x) > 0` for `x ≥ 0.3725074108`. -/
theorem expIntegralEi_pos_of_le {x : ℝ} (hx : 0.3725074108 ≤ x) : 0 < expIntegralEi x := by
  have h0 : (0 : ℝ) < 0.3725074108 := by norm_num
  exact expIntegralEi_upper_endpoint_pos.trans_le
    (strictMonoOn_expIntegralEi.monotoneOn h0 (h0.trans_le hx) hx)

/-- **DLMF 6.13.1**: every real zero of `Ei` lies in `(0.3725074107, 0.3725074108)`. -/
theorem mem_Ioo_of_expIntegralEi_eq_zero {x : ℝ} (hx : expIntegralEi x = 0) :
    x ∈ Ioo (0.3725074107 : ℝ) 0.3725074108 := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [expIntegralEi_zero] at hx
    linarith [Real.one_half_lt_eulerMascheroniConstant]
  constructor
  · by_contra! h
    exact (expIntegralEi_neg_of_le hx0 h).ne hx
  · by_contra! h
    exact (expIntegralEi_pos_of_le h).ne' hx

/-- `Ei` has exactly one positive zero. By `TauCeti.Real.mem_Ioo_of_expIntegralEi_eq_zero` it is the
only real zero of `Ei`, and it lies in `(0.3725074107, 0.3725074108)`. -/
theorem existsUnique_expIntegralEi_eq_zero : ∃! x : ℝ, 0 < x ∧ expIntegralEi x = 0 := by
  have hc : ContinuousOn expIntegralEi (Icc 0.3725074107 0.3725074108) :=
    continuousOn_expIntegralEi.mono fun x hx ↦
      ((by norm_num : (0 : ℝ) < 0.3725074107).trans_le hx.1).ne'
  obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc (by norm_num) hc
    ⟨expIntegralEi_lower_endpoint_neg.le, expIntegralEi_upper_endpoint_pos.le⟩
  have hpos : 0 < x := (by norm_num : (0 : ℝ) < 0.3725074107).trans_le hx.1
  exact ⟨x, ⟨hpos, hx0⟩, fun y hy ↦
    strictMonoOn_expIntegralEi.injOn hy.1 hpos (hy.2.trans hx0.symm)⟩

end TauCeti.Real
