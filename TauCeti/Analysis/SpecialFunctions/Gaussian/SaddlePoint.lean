/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Analysis.SpecialFunctions.Complex.Log.Bounds
import TauCeti.Analysis.SpecialFunctions.Gaussian.Moments
import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub

/-!
# The Gaussian approximation of `e^{α (t − log (1 + t))}` near its saddle point

The function `t − log (1 + t) = t²/2 − t³/3 + ⋯` is the phase of the integrals of `t^a e^{−t}` and
of `t^{−a} e^t` after rescaling the variable about the saddle point `t = a`. This file compares
`e^{α (t − log (1 + t))}` with the Gaussian `e^{α t²/2}` times its first correction `1 − α t³/3`,
for a complex parameter `α` and complex `t` in a fixed neighbourhood of `0`. In the scaled real
variable `s`, with `t = s √(2/a)` and `α = −a`, the estimate extends to every `s > −√(a/2)`
bounded above, with an error `O(a⁻¹)` relative to a Gaussian weight. Integrated over `[0, y]`, it
gives the expansion of the integral with remainder `O(a⁻¹)`, uniformly for bounded `y`.

## Main results

* `Complex.norm_cexp_mul_sub_log_one_add_sub_le`: for `|t| ≤ 1/2`,
  `|e^{α(t − log(1 + t))} − e^{α t²/2} (1 − α t³/3)|` is at most
  `(|α| |t|⁴ + |α|² |t|⁶) e^{Re (α t²/2) + |α| |t|³}`;
* `Real.abs_exp_mul_sub_log_one_add_sub_le_of_abs_le`: the same bound for real `α` and `t`;
* `Real.abs_exp_mul_sub_log_one_add_sub_le`: the real form in the scaled variable `s`, for
  `t = s √(2/a)`, `α = c a` and `32 s² ≤ a`;
* `Real.exists_abs_exp_mul_log_sub_gaussian_le`: with `h_a(s) = a log(1 + s √(2/a)) − s √(2a)`,
  `|e^{h_a(s)} − e^{−s²} (1 + (2√2/3) s³/√a)| ≤ C a⁻¹ (1 + s⁶) e^{−s²/2}` for
  `−√(a/2) < s ≤ Y` and `a ≥ a₀(Y)`, where `C` does not depend on `Y`;
* `Real.isBigO_integral_exp_mul_sub_log_one_add_sub`: with `t = s √(2/a)`, the integral
  `∫₀^y e^{c a (t − log(1 + t))} ds` is
  `∫₀^y e^{c s²} ds − √2/(3c√a) ((c y² − 1) e^{c y²} + 1) + O(a⁻¹)`, uniformly for `y ∈ [−Y, Y]`;
* `Real.isBigO_integral_exp_mul_sub_log_one_add_one`: the same integral is bounded, uniformly for
  `y ∈ [−Y, Y]`.
-/

public section

open Finset

namespace Complex

/-- **Gaussian approximation at the saddle point of `t − log (1 + t)`.** For `‖t‖ ≤ 1/2` and every
complex `α`, `e^{α(t − log(1 + t))}` is `e^{α t²/2} (1 − α t³/3)` up to an error of at most
`(|α| |t|⁴ + |α|² |t|⁶) e^{|α| |t|³}` times the size `e^{Re (α t²/2)}` of the Gaussian. -/
theorem norm_cexp_mul_sub_log_one_add_sub_le (α : ℂ) {t : ℂ} (ht : ‖t‖ ≤ 1 / 2) :
    ‖cexp (α * (t - log (1 + t))) - cexp (α * t ^ 2 / 2) * (1 - α * t ^ 3 / 3)‖ ≤
      (‖α‖ * ‖t‖ ^ 4 + ‖α‖ ^ 2 * ‖t‖ ^ 6) *
        Real.exp ((α * t ^ 2 / 2).re + ‖α‖ * ‖t‖ ^ 3) := by
  set δ : ℂ := α * (t - log (1 + t) - t ^ 2 / 2) with hδ
  have hrem : ‖δ + α * t ^ 3 / 3‖ ≤ ‖α‖ * ‖t‖ ^ 4 / 2 := by
    have h : δ + α * t ^ 3 / 3 = α * (t - log (1 + t) - t ^ 2 / 2 + t ^ 3 / 3) := by
      rw [hδ]; ring
    rw [h, norm_mul, mul_div_assoc]
    gcongr
    exact norm_sub_log_one_add_sub_sq_add_cube_le ht
  have hδ3 : ‖δ‖ ≤ ‖α‖ * ‖t‖ ^ 3 := by
    have h3 : ‖α * t ^ 3 / 3‖ = ‖α‖ * ‖t‖ ^ 3 / 3 := by simp
    have h4 : ‖α‖ * ‖t‖ ^ 4 ≤ ‖α‖ * ‖t‖ ^ 3 * (1 / 2) := by
      rw [pow_succ, ← mul_assoc]
      gcongr
    have h := norm_sub_le (δ + α * t ^ 3 / 3) (α * t ^ 3 / 3)
    rw [add_sub_cancel_right] at h
    nlinarith [norm_nonneg α, pow_nonneg (norm_nonneg t) 3,
      mul_nonneg (norm_nonneg α) (pow_nonneg (norm_nonneg t) 3)]
  have hexp : ‖cexp δ - 1 - δ‖ ≤ ‖δ‖ ^ 2 * Real.exp ‖δ‖ := by
    simpa [sum_range_succ, sub_sub] using norm_exp_sub_sum_le_norm_mul_exp δ 2
  have hsplit : cexp (α * (t - log (1 + t))) = cexp (α * t ^ 2 / 2) * cexp δ := by
    rw [← exp_add, hδ]
    ring_nf
  have hone : (1 : ℝ) ≤ Real.exp (‖α‖ * ‖t‖ ^ 3) := Real.one_le_exp (by positivity)
  calc ‖cexp (α * (t - log (1 + t))) - cexp (α * t ^ 2 / 2) * (1 - α * t ^ 3 / 3)‖
      = Real.exp (α * t ^ 2 / 2).re * ‖(cexp δ - 1 - δ) + (δ + α * t ^ 3 / 3)‖ := by
        rw [hsplit, ← norm_exp, ← norm_mul]
        ring_nf
    _ ≤ Real.exp (α * t ^ 2 / 2).re *
          ((‖α‖ * ‖t‖ ^ 3) ^ 2 * Real.exp (‖α‖ * ‖t‖ ^ 3) +
            ‖α‖ * ‖t‖ ^ 4 * Real.exp (‖α‖ * ‖t‖ ^ 3)) := by
        gcongr
        refine (norm_add_le _ _).trans (add_le_add (hexp.trans (by gcongr)) (hrem.trans ?_))
        have h0 : 0 ≤ ‖α‖ * ‖t‖ ^ 4 := by positivity
        nlinarith
    _ = _ := by
        rw [Real.exp_add]
        ring

end Complex

namespace Real

/-- Powers of the unscaled variable `t` when `a t² = 2 s²` and `32 s² ≤ a`. -/
private theorem saddle_scaling {a s t : ℝ} (ha : 0 < a) (ht2 : a * t ^ 2 = 2 * s ^ 2)
    (hs : 32 * s ^ 2 ≤ a) :
    |t| ≤ 1 / 4 ∧ a * |t| ^ 3 ≤ s ^ 2 / 2 ∧ a * |t| ^ 4 = 4 * s ^ 4 * a⁻¹ ∧
      a ^ 2 * |t| ^ 6 = 8 * s ^ 6 * a⁻¹ := by
  have habs : |t| ≤ 1 / 4 := by
    refine abs_le_of_sq_le_sq ?_ (by norm_num)
    have : a * t ^ 2 ≤ a * (1 / 4) ^ 2 := by rw [ht2]; linarith
    exact le_of_mul_le_mul_left this ha
  refine ⟨habs, ?_, ?_, ?_⟩
  · have h : a * |t| ^ 3 = a * t ^ 2 * |t| := by rw [← sq_abs t]; ring
    rw [h, ht2]
    nlinarith [sq_nonneg s]
  · have h : a * |t| ^ 4 = (a * t ^ 2) ^ 2 * a⁻¹ := by
      rw [(show Even 4 by decide).pow_abs]
      field_simp
    rw [h, ht2]
    ring
  · have h : a ^ 2 * |t| ^ 6 = (a * t ^ 2) ^ 3 * a⁻¹ := by
      rw [(show Even 6 by decide).pow_abs]
      field_simp
    rw [h, ht2]
    ring

/-- **Gaussian approximation at the saddle point of `t − log (1 + t)`**, on the real line: the form
of `Complex.norm_cexp_mul_sub_log_one_add_sub_le` for real `α` and `t`. -/
theorem abs_exp_mul_sub_log_one_add_sub_le_of_abs_le (α : ℝ) {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |exp (α * (t - log (1 + t))) - exp (α * t ^ 2 / 2) * (1 - α * t ^ 3 / 3)| ≤
      (|α| * |t| ^ 4 + |α| ^ 2 * |t| ^ 6) * exp (α * t ^ 2 / 2 + |α| * |t| ^ 3) := by
  have h := Complex.norm_cexp_mul_sub_log_one_add_sub_le (α : ℂ) (t := (t : ℂ))
    (by rwa [Complex.norm_real, norm_eq_abs])
  have h1t : 0 ≤ 1 + t := by linarith [neg_abs_le t]
  have hcast : Complex.exp ((α : ℂ) * (t - Complex.log (1 + t))) -
      Complex.exp ((α : ℂ) * t ^ 2 / 2) * (1 - (α : ℂ) * t ^ 3 / 3) =
      ((exp (α * (t - log (1 + t))) - exp (α * t ^ 2 / 2) * (1 - α * t ^ 3 / 3) : ℝ) : ℂ) := by
    push_cast [Complex.ofReal_log h1t]
    rfl
  have hre : ((α : ℂ) * (t : ℂ) ^ 2 / 2).re = α * t ^ 2 / 2 := by
    rw [← Complex.ofReal_re (α * t ^ 2 / 2)]
    push_cast
    rfl
  rwa [hcast, hre, Complex.norm_real, Complex.norm_real, Complex.norm_real] at h

/-- The scaled form of `Complex.norm_cexp_mul_sub_log_one_add_sub_le` on the real line, where
`t = s √(2/a)` and `α = c a`: for `a ≥ 32 s²`, `e^{c a (t − log(1 + t))}` is
`e^{c s²} (1 − c (2√2/3) s³/√a)` up to an error of at most
`8 (|c| + c²) (s⁴ + s⁶) a⁻¹ e^{c s² + |c| s²/2}`. For fixed `c` this is `O(a⁻¹)` as `a → +∞`,
uniformly for `s` in a bounded set. -/
theorem abs_exp_mul_sub_log_one_add_sub_le (c : ℝ) {a s : ℝ} (hs : 32 * s ^ 2 ≤ a) :
    |exp (c * a * (√(2 / a) * s - log (1 + √(2 / a) * s))) -
        exp (c * s ^ 2) * (1 - c * (2 * √2 / 3) * s ^ 3 / √a)| ≤
      8 * (|c| + c ^ 2) * (s ^ 4 + s ^ 6) * a⁻¹ * exp (c * s ^ 2 + |c| * s ^ 2 / 2) := by
  rcases (le_trans (by positivity) hs : 0 ≤ a).eq_or_lt with rfl | ha
  · have hs0 : s = 0 := by nlinarith [sq_nonneg s]
    simp [hs0]
  set t : ℝ := √(2 / a) * s with ht
  have ht2 : a * t ^ 2 = 2 * s ^ 2 := by
    rw [ht, mul_comm √(2 / a), mul_sq_mul_sqrt_div (by positivity) ha.ne', mul_comm]
  have ht3 : a * t ^ 3 = 2 * √2 * s ^ 3 / √a := by
    have h : a * t ^ 3 = a * t ^ 2 * t := by ring
    rw [h, ht2, ht, sqrt_div zero_le_two]
    ring
  obtain ⟨habs, hb3, hb4, hb6⟩ := saddle_scaling ha ht2 hs
  have h := abs_exp_mul_sub_log_one_add_sub_le_of_abs_le (c * a) (t := t) (by linarith)
  have e2 : c * a * t ^ 2 / 2 = c * s ^ 2 := by linear_combination (c / 2) * ht2
  have e3 : c * a * t ^ 3 / 3 = c * (2 * √2 / 3) * s ^ 3 / √a := by
    linear_combination (c / 3) * ht3
  have e6 : (|c| * a) ^ 2 * |t| ^ 6 = c ^ 2 * (8 * s ^ 6 * a⁻¹) := by
    rw [mul_pow, sq_abs, mul_assoc, hb6]
  rw [e2, e3, abs_mul, abs_of_pos ha, e6, mul_assoc |c| a, hb4, mul_assoc |c| a] at h
  refine h.trans ?_
  have hs4 : 0 ≤ s ^ 4 * a⁻¹ := by positivity
  have hs6 : 0 ≤ s ^ 6 * a⁻¹ := by positivity
  gcongr ?_ * exp (_ + ?_)
  · nlinarith [mul_nonneg (abs_nonneg c) hs4, mul_nonneg (abs_nonneg c) hs6,
      mul_nonneg (sq_nonneg c) hs4, mul_nonneg (sq_nonneg c) hs6]
  · calc |c| * (a * |t| ^ 3) ≤ |c| * (s ^ 2 / 2) := by gcongr
      _ = |c| * s ^ 2 / 2 := by ring

/-- To the left of the saddle point the integrand is dominated by the Gaussian. -/
private theorem exp_mul_log_sub_le {a s : ℝ} (ha : 0 < a) (hs : -√(a / 2) < s) (hs0 : s ≤ 0) :
    exp (a * log (1 + s * √(2 / a)) - s * √(2 * a)) ≤ exp (-s ^ 2) := by
  have hx1 : -1 < s * √(2 / a) := by
    have h : √(a / 2) * √(2 / a) = 1 := sqrt_mul_sqrt_of_mul_eq_one (by positivity) (by
      rw [div_mul_div_cancel₀ ha.ne', div_self two_ne_zero])
    have h2 : 0 < √(2 / a) := by positivity
    nlinarith
  have hx0 : 0 ≤ -(s * √(2 / a)) := by
    rw [← neg_mul]
    exact mul_nonneg (neg_nonneg.2 hs0) (sqrt_nonneg _)
  have hlog : log (1 + s * √(2 / a)) ≤ s * √(2 / a) - (s * √(2 / a)) ^ 2 / 2 := by
    have h := neg_log_one_sub_sub_sum_Icc_nonneg hx0 (by linarith) 2
    generalize s * √(2 / a) = x at h ⊢
    norm_num [sum_Icc_succ_top] at h
    linarith
  have h := mul_le_mul_of_nonneg_left hlog ha.le
  have h2 : a * (s * √(2 / a) - (s * √(2 / a)) ^ 2 / 2) = s * √(2 * a) - s ^ 2 := by
    rw [sqrt_mul_eq_mul_sqrt_div 2 ha.le]
    linear_combination -(1 / 2) * mul_sq_mul_sqrt_div (u := 2) (by positivity) ha.ne' s
  exact exp_le_exp.2 (by linarith)

/-- The estimate of `Real.exists_abs_exp_mul_log_sub_gaussian_le` in the left tail
`s < −√(a/32)`, where each term is separately small. -/
private theorem abs_exp_mul_log_sub_gaussian_le_of_lt {a s : ℝ} (ha : 0 < a) (hs : -√(a / 2) < s)
    (hs0 : s ≤ 0) (hlarge : a < 32 * s ^ 2) :
    |exp (a * log (1 + s * √(2 / a)) - s * √(2 * a)) -
        exp (-s ^ 2) * (1 + 2 * √2 / 3 * s ^ 3 / √a)| ≤
      100 * a⁻¹ * (1 + s ^ 6) * exp (-s ^ 2 / 2) := by
  have h1a : 1 ≤ 32 * s ^ 2 * a⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ ha]
    linarith
  have hcub : |2 * √2 / 3 * s ^ 3 / √a| ≤ 1 / 2 + s ^ 6 * a⁻¹ := by
    have h3 : (2 * √2 / 3 * s ^ 3 / √a) ^ 2 = 8 / 9 * (s ^ 6 * a⁻¹) := by
      rw [div_sqrt_sq ha.le, mul_pow, div_pow, mul_pow, sq_sqrt zero_le_two]
      ring
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    rw [h3]
    nlinarith [sq_nonneg (s ^ 6 * a⁻¹ - 1 / 2)]
  have hexp : exp (-s ^ 2) ≤ exp (-s ^ 2 / 2) := exp_le_exp.2 (by nlinarith [sq_nonneg s])
  calc |exp (a * log (1 + s * √(2 / a)) - s * √(2 * a)) -
        exp (-s ^ 2) * (1 + 2 * √2 / 3 * s ^ 3 / √a)|
      ≤ exp (-s ^ 2) + exp (-s ^ 2) * (1 + (1 / 2 + s ^ 6 * a⁻¹)) := by
        refine (abs_sub _ _).trans (add_le_add ?_ ?_)
        · rw [abs_exp]
          exact exp_mul_log_sub_le ha hs hs0
        · rw [abs_mul, abs_exp]
          gcongr
          exact (abs_add_le _ _).trans (by rw [abs_one]; gcongr)
    _ = (5 / 2 + s ^ 6 * a⁻¹) * exp (-s ^ 2) := by ring
    _ ≤ 100 * a⁻¹ * (1 + s ^ 6) * exp (-s ^ 2 / 2) := by
        gcongr ?_ * ?_
        have hs2 : s ^ 2 ≤ 1 + s ^ 6 := by nlinarith [sq_nonneg (s ^ 2 - 1), sq_nonneg s]
        have hinv : 0 ≤ a⁻¹ := by positivity
        have hs6 : 0 ≤ s ^ 6 := by positivity
        nlinarith [mul_le_mul_of_nonneg_right hs2 hinv, mul_nonneg hs6 hinv]

/-- **The uniform Gaussian estimate with a moving endpoint.** For
`h_a(s) = a log(1 + s √(2/a)) − s √(2a)` there is a constant `C` such that, for every `Y`,
`|e^{h_a(s)} − e^{−s²} (1 + (2√2/3) s³/√a)| ≤ C a⁻¹ (1 + s⁶) e^{−s²/2}` for all
`−√(a/2) < s ≤ Y` once `a` is large enough, depending on `Y`. -/
theorem exists_abs_exp_mul_log_sub_gaussian_le :
    ∃ C : ℝ, ∀ Y : ℝ, ∀ᶠ a in Filter.atTop, ∀ s ∈ Set.Ioc (-√(a / 2)) Y,
      |exp (a * log (1 + s * √(2 / a)) - s * √(2 * a)) -
          exp (-s ^ 2) * (1 + 2 * √2 / 3 * s ^ 3 / √a)| ≤
        C * a⁻¹ * (1 + s ^ 6) * exp (-s ^ 2 / 2) := by
  refine ⟨100, fun Y => ?_⟩
  filter_upwards [Filter.eventually_gt_atTop 0, Filter.eventually_ge_atTop (32 * Y ^ 2)]
    with a ha haY s hs
  rcases le_or_gt (32 * s ^ 2) a with hsmall | hlarge
  · -- the central range, where the Taylor expansion of the phase applies
    have h := abs_exp_mul_sub_log_one_add_sub_le (-1) hsmall
    have hphase : a * log (1 + s * √(2 / a)) - s * √(2 * a) =
        -1 * a * (√(2 / a) * s - log (1 + √(2 / a) * s)) := by
      rw [sqrt_mul_eq_mul_sqrt_div 2 ha.le, mul_comm s √(2 / a)]
      ring
    have hgauss : exp (-1 * s ^ 2) * (1 - -1 * (2 * √2 / 3) * s ^ 3 / √a) =
        exp (-s ^ 2) * (1 + 2 * √2 / 3 * s ^ 3 / √a) := by ring_nf
    have hexp : -1 * s ^ 2 + |(-1 : ℝ)| * s ^ 2 / 2 = -s ^ 2 / 2 := by
      rw [abs_neg, abs_one]
      ring
    rw [hgauss, hexp, abs_neg, abs_one] at h
    rw [hphase]
    refine h.trans ?_
    gcongr ?_ * _
    have hs46 : s ^ 4 ≤ 1 + s ^ 6 := by nlinarith [sq_nonneg (s ^ 2 - 1), sq_nonneg s]
    have hs6 : 0 ≤ s ^ 6 := by positivity
    have hinv : 0 ≤ a⁻¹ := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hs46 hinv, mul_nonneg hs6 hinv]
  · refine abs_exp_mul_log_sub_gaussian_le_of_lt ha hs.1 ?_ hlarge
    by_contra! h0
    nlinarith [hs.2]

/-! ### Integrated estimates -/

open Asymptotics Filter Topology

/-- The integral of the two-term Gaussian approximation, in closed form. -/
private theorem integral_exp_mul_sq_mul_one_sub (c a y : ℝ) :
    ∫ s in (0 : ℝ)..y, exp (c * s ^ 2) * (1 - c * (2 * √2 / 3) * s ^ 3 / √a) =
      (∫ s in (0 : ℝ)..y, exp (c * s ^ 2)) -
        √2 / (3 * c * √a) * ((c * y ^ 2 - 1) * exp (c * y ^ 2) + 1) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  have hint : ∫ s in (0 : ℝ)..y, exp (c * s ^ 2) * (c * (2 * √2 / 3) * s ^ 3 / √a) =
      √2 / (3 * c * √a) * ((c * y ^ 2 - 1) * exp (c * y ^ 2) + 1) := by
    have h (s : ℝ) : exp (c * s ^ 2) * (c * (2 * √2 / 3) * s ^ 3 / √a) =
        c * (2 * √2 / 3) / √a * (s ^ 3 * exp (c * s ^ 2)) := by ring
    simp_rw [h]
    rw [intervalIntegral.integral_const_mul, TauCeti.integral_pow_three_mul_exp_mul_sq hc]
    simp
    field_simp
  simp_rw [mul_sub, mul_one]
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), hint]

/-- **The integrated Gaussian approximation at the saddle point of `t − log (1 + t)`.** With
`t = s √(2/a)`, for every real `c`, the integral `∫₀^y e^{c a (t − log(1 + t))} ds` is
`∫₀^y e^{c s²} ds − √2/(3c√a) ((c y² − 1) e^{c y²} + 1) + O(a⁻¹)` as `a → +∞`, uniformly for
`y ∈ [−Y, Y]`. For `c = 0` the term with `√a` is `0`, by the convention for division by zero, and
both integrals are `y`. -/
theorem isBigO_integral_exp_mul_sub_log_one_add_sub (c Y : ℝ) :
    (fun q : ℝ × ℝ =>
        (∫ s in (0 : ℝ)..q.2, exp (c * q.1 * (√(2 / q.1) * s - log (1 + √(2 / q.1) * s)))) -
          ((∫ s in (0 : ℝ)..q.2, exp (c * s ^ 2)) -
            √2 / (3 * c * √q.1) * ((c * q.2 ^ 2 - 1) * exp (c * q.2 ^ 2) + 1)))
      =O[atTop ×ˢ 𝓟 (Set.Icc (-Y) Y)] fun q => q.1⁻¹ := by
  refine IsBigO.of_bound
    (8 * (|c| + c ^ 2) * (Y ^ 4 + Y ^ 6) * exp (|c| * Y ^ 2 + |c| * Y ^ 2 / 2) * Y) ?_
  rw [eventually_prod_principal_iff]
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (32 * Y ^ 2)] with a ha haY y hy
  have hs {s : ℝ} (hs : s ∈ Set.uIcc 0 y) : |s| ≤ Y := by
    have h := Set.abs_sub_left_of_mem_uIcc hs
    rw [sub_zero, sub_zero] at h
    exact h.trans (abs_le.2 hy)
  have hsq {s : ℝ} (h : |s| ≤ Y) : s ^ 2 ≤ Y ^ 2 := by
    rw [← sq_abs]
    gcongr
  have hcont : ContinuousOn
      (fun s : ℝ => exp (c * a * (√(2 / a) * s - log (1 + √(2 / a) * s))))
      (Set.uIcc 0 y) := by
    refine ContinuousOn.rexp (continuousOn_const.mul ((by fun_prop : Continuous fun s : ℝ =>
      √(2 / a) * s).continuousOn.sub (ContinuousOn.log (by fun_prop) fun s hs' => ?_)))
    have h : (√(2 / a) * s) ^ 2 ≤ (1 / 2) ^ 2 := by
      rw [mul_pow, sq_sqrt (by positivity), div_mul_eq_mul_div, div_le_iff₀ ha]
      linarith [hsq (hs hs')]
    linarith [(abs_le.1 (abs_le_of_sq_le_sq h (by norm_num))).1]
  rw [← integral_exp_mul_sq_mul_one_sub, ← intervalIntegral.integral_sub
    hcont.intervalIntegrable (Continuous.intervalIntegrable (by fun_prop) _ _)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 8 * (|c| + c ^ 2) *
    (Y ^ 4 + Y ^ 6) * a⁻¹ * exp (|c| * Y ^ 2 + |c| * Y ^ 2 / 2)) fun s hs' => ?_).trans ?_
  · have hsY := hs (Set.uIoc_subset_uIcc hs')
    have h2 := hsq hsY
    refine (abs_exp_mul_sub_log_one_add_sub_le c (by linarith)).trans ?_
    have h4 : s ^ 4 ≤ Y ^ 4 := by
      rw [← (show Even 4 by decide).pow_abs]
      gcongr
    have h6 : s ^ 6 ≤ Y ^ 6 := by
      rw [← (show Even 6 by decide).pow_abs]
      gcongr
    have hcs : c * s ^ 2 ≤ |c| * Y ^ 2 :=
      mul_le_mul (le_abs_self c) h2 (sq_nonneg s) (abs_nonneg c)
    gcongr
  · rw [sub_zero, norm_of_nonneg (by positivity : (0 : ℝ) ≤ a⁻¹)]
    calc _ ≤ 8 * (|c| + c ^ 2) * (Y ^ 4 + Y ^ 6) * a⁻¹ *
          exp (|c| * Y ^ 2 + |c| * Y ^ 2 / 2) * Y := by
          gcongr
          exact abs_le.2 hy
      _ = _ := by ring

/-- A continuous function of `y` alone is bounded for `y` in a bounded interval. -/
private theorem isBigO_one_comp_snd {g : ℝ → ℝ} (hg : Continuous g) (Y : ℝ) :
    (fun q : ℝ × ℝ => g q.2) =O[atTop ×ˢ 𝓟 (Set.Icc (-Y) Y)] fun _ => (1 : ℝ) :=
  (hg.continuousOn.isBigO_principal isCompact_Icc (c := (1 : ℝ)) (by norm_num)).comp_snd atTop

/-- The integral `∫₀^y e^{c a (t − log(1 + t))} ds`, with `t = s √(2/a)`, is bounded as `a → +∞`,
uniformly for `y ∈ [−Y, Y]`. -/
theorem isBigO_integral_exp_mul_sub_log_one_add_one (c Y : ℝ) :
    (fun q : ℝ × ℝ =>
        ∫ s in (0 : ℝ)..q.2, exp (c * q.1 * (√(2 / q.1) * s - log (1 + √(2 / q.1) * s))))
      =O[atTop ×ˢ 𝓟 (Set.Icc (-Y) Y)] fun _ => (1 : ℝ) := by
  have hinv : (fun q : ℝ × ℝ => q.1⁻¹) =O[atTop ×ˢ 𝓟 (Set.Icc (-Y) Y)] fun _ => (1 : ℝ) :=
    (tendsto_inv_atTop_zero.isBigO_one ℝ).comp_tendsto tendsto_fst
  have hsqrt : (fun q : ℝ × ℝ => √2 / (3 * c * √q.1)) =O[atTop ×ˢ 𝓟 (Set.Icc (-Y) Y)]
      fun _ => (1 : ℝ) := by
    have h : Tendsto (fun a : ℝ => √2 / (3 * c) * (√a)⁻¹) atTop (𝓝 (√2 / (3 * c) * 0)) :=
      tendsto_sqrt_atTop.inv_tendsto_atTop.const_mul _
    refine ((h.isBigO_one ℝ).comp_tendsto tendsto_fst).congr_left fun q => ?_
    simp only [Function.comp_apply]
    rw [← div_eq_mul_inv, div_div]
  have h1 := isBigO_one_comp_snd (g := fun y => ∫ s in (0 : ℝ)..y, exp (c * s ^ 2))
    (intervalIntegral.continuous_primitive
      (fun _ _ => Continuous.intervalIntegrable (by fun_prop) _ _) 0) Y
  have h2 := isBigO_one_comp_snd (g := fun y => (c * y ^ 2 - 1) * exp (c * y ^ 2) + 1)
    (by fun_prop) Y
  exact (((isBigO_integral_exp_mul_sub_log_one_add_sub c Y).trans hinv).add
    (h1.sub ((hsqrt.mul h2).congr_right fun _ => mul_one _))).congr_left fun q => by ring

end Real
