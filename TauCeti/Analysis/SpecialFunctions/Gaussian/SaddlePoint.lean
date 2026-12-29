/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub

/-!
# The Gaussian approximation of `e^{α (t − log (1 + t))}` near its saddle point

The function `t − log (1 + t) = t²/2 − t³/3 + ⋯` is the phase of the integrals of `t^a e^{−t}` and
of `t^{−a} e^t` after rescaling the variable about the saddle point `t = a`. This file compares
`e^{α (t − log (1 + t))}` with the Gaussian `e^{α t²/2}` times its first correction `1 − α t³/3`,
for a complex parameter `α` and complex `t` in a fixed neighbourhood of `0`. In the scaled real
variable `s`, with `t = s √(2/a)` and `α = −a`, the estimate extends to every `s > −√(a/2)`
bounded above, with an error `O(a⁻¹)` relative to a Gaussian weight.

## Main results

* `Complex.norm_cexp_mul_sub_log_one_add_sub_le`: for `|t| ≤ 1/2`,
  `|e^{α(t − log(1 + t))} − e^{α t²/2} (1 − α t³/3)|` is at most
  `(|α| |t|⁴ + |α|² |t|⁶) e^{Re (α t²/2) + |α| |t|³}`;
* `Real.abs_exp_mul_sub_log_one_add_sub_le`: its real form in the scaled variable `s`, for
  `t = s √(2/a)`, `α = c a` and `32 s² ≤ a`;
* `Real.exists_abs_exp_mul_log_sub_gaussian_le`: with `h_a(s) = a log(1 + s √(2/a)) − s √(2a)`,
  `|e^{h_a(s)} − e^{−s²} (1 + (2√2/3) s³/√a)| ≤ C a⁻¹ (1 + s⁶) e^{−s²/2}` for
  `−√(a/2) < s ≤ Y` and `a ≥ a₀(Y)`, where `C` does not depend on `Y`.
-/

public section

open Finset

namespace Complex

/-- The third-order Taylor remainder of `t − log (1 + t)`. -/
private theorem norm_sub_log_one_add_sub_le {t : ℂ} (ht : ‖t‖ ≤ 1 / 2) :
    ‖t - log (1 + t) - t ^ 2 / 2 + t ^ 3 / 3‖ ≤ ‖t‖ ^ 4 / 2 := by
  have h := norm_log_sub_logTaylor_le 3 (z := t) (by linarith)
  have hT : logTaylor (3 + 1) t = t - t ^ 2 / 2 + t ^ 3 / 3 := by
    simp [logTaylor, sum_range_succ]
    ring
  have hinv : (1 - ‖t‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) two_pos]
    linarith
  rw [hT, norm_sub_rev] at h
  calc ‖t - log (1 + t) - t ^ 2 / 2 + t ^ 3 / 3‖
      = ‖t - t ^ 2 / 2 + t ^ 3 / 3 - log (1 + t)‖ := by ring_nf
    _ ≤ ‖t‖ ^ (3 + 1) * (1 - ‖t‖)⁻¹ / ((3 : ℕ) + 1) := h
    _ ≤ ‖t‖ ^ (3 + 1) * 2 / ((3 : ℕ) + 1) := by gcongr
    _ = ‖t‖ ^ 4 / 2 := by push_cast; ring

/-- **Gaussian approximation at the saddle point of `t − log (1 + t)`.** For `‖t‖ ≤ 1/2` and every
complex `α`, `e^{α(t − log(1 + t))}` is `e^{α t²/2} (1 − α t³/3)` up to an error of order
`|α| |t|⁴ + |α|² |t|⁶`, relative to the size of the Gaussian. -/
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
    exact norm_sub_log_one_add_sub_le ht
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

/-- `Complex.norm_cexp_mul_sub_log_one_add_sub_le` for real `α` and `t`. -/
private theorem abs_exp_mul_sub_log_one_add_sub_le_of_abs_le (α : ℝ) {t : ℝ} (ht : |t| ≤ 1 / 2) :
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
`e^{c s²} (1 − c (2√2/3) s³/√a)` up to `O(a⁻¹)`. -/
theorem abs_exp_mul_sub_log_one_add_sub_le (c : ℝ) {a s : ℝ} (hs : 32 * s ^ 2 ≤ a) :
    |exp (c * a * (√(2 / a) * s - log (1 + √(2 / a) * s))) -
        exp (c * s ^ 2) * (1 - c * (2 * √2 / 3) * s ^ 3 / √a)| ≤
      8 * (|c| + c ^ 2) * (s ^ 4 + s ^ 6) * a⁻¹ * exp (c * s ^ 2 + |c| * s ^ 2 / 2) := by
  rcases (le_trans (by positivity) hs : 0 ≤ a).eq_or_lt with rfl | ha
  · have hs0 : s = 0 := by nlinarith [sq_nonneg s]
    simp [hs0]
  set t : ℝ := √(2 / a) * s with ht
  have ht2 : a * t ^ 2 = 2 * s ^ 2 := by
    rw [ht, mul_pow, sq_sqrt (by positivity)]
    field_simp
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
  have hmul : √(2 * a) = a * √(2 / a) := by
    rw [(by field_simp : 2 * a = a ^ 2 * (2 / a)), sqrt_mul (sq_nonneg a), sqrt_sq ha.le]
  have hx1 : -1 < s * √(2 / a) := by
    have h : √(a / 2) * √(2 / a) = 1 := by
      rw [← sqrt_mul (by positivity), div_mul_div_comm, mul_comm a, div_self (by positivity),
        sqrt_one]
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
    rw [hmul, mul_pow, sq_sqrt (by positivity)]
    field_simp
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
      rw [div_pow, mul_pow, div_pow, mul_pow, sq_sqrt zero_le_two, sq_sqrt ha.le]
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
      rw [(by field_simp : 2 * a = a ^ 2 * (2 / a)), sqrt_mul (sq_nonneg a), sqrt_sq ha.le,
        mul_comm s √(2 / a)]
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

end Real
