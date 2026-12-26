/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Chebyshev.AbelSummation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.SpecialFunctions.Log.TwoAdd

/-!
# Power-scale errors for prime counts in arithmetic progressions

Center Abel summation by the density `1 / φ(q)`. The term at two cancels even when
the class contains the prime two. Given an error of size `C t^σ log² t` in the weighted
prime count, integrate `C t^(σ - 1)` exactly. In particular the difference between the
ordinary counting error and the weighted error divided by the logarithm is bounded on
the smaller scale `x^σ`, uniformly in `σ ≥ 1/2`. At `σ = 0` the integral becomes a logarithm.
Applying this case with a constant envelope also gives a uniform bound for every `σ ≥ 0`.
-/

public section

open MeasureTheory Set
open scoped Chebyshev

namespace Chebyshev

open TauCeti.Real (logIntegral logIntegral_two hasDerivAt_logIntegral)

private theorem thetaAP_two_eq_primeCountAP_mul_log (q : ℕ) (a : ZMod q) :
    thetaAP q a 2 = (primeCountAP q a 2 : ℝ) * Real.log 2 := by
  rw [thetaAP_def, primeCountAP_def, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  obtain ⟨hle, hprime⟩ := Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1
  have h : p = 2 := le_antisymm (by simpa using hle) hprime.two_le
  simp [h]

/-- Exact centered Abel formula. The contribution of the possible prime at the lower
cutoff cancels, leaving only the normalization of the logarithmic integral. -/
theorem primeCountAP_sub_logIntegral_div_totient_sub_eq (q : ℕ) (a : ZMod q)
    {x : ℝ} (hx : 2 ≤ x) :
    (primeCountAP q a x : ℝ) - logIntegral x / q.totient -
      (thetaAP q a x - x / q.totient) / Real.log x =
        2 / q.totient / Real.log 2 +
          ∫ t in 2..x, (thetaAP q a t - t / q.totient) / (t * Real.log t ^ 2) := by
  have hB {t : ℝ} (ht : 2 ≤ t) :
      HasDerivAt (fun y ↦ logIntegral y / q.totient) (1 / q.totient / Real.log t) t := by
    convert (hasDerivAt_logIntegral (one_lt_two.trans_le ht)).div_const (q.totient : ℝ)
      using 1
    ring
  have h := primeCountAP_sub_eq_of_thetaAP q a (A := fun t ↦ t / q.totient)
    (B := fun t ↦ logIntegral t / q.totient) (D := fun _ ↦ 1 / q.totient)
    one_lt_two (one_lt_two.trans_le hx) (by fun_prop)
    (fun t ht ↦ by
      rw [uIcc_of_le hx] at ht
      exact (hB ht.1).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hasDerivAt_id' t).div_const _)
    (fun _ ht ↦ hB ((min_eq_left hx).symm.trans_le ht.1.le))
  rw [logIntegral_two, zero_div, thetaAP_two_eq_primeCountAP_mul_log,
    sub_div _ _ (Real.log 2), mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne'] at h
  linarith

private theorem abs_thetaAP_error_integral_le {q : ℕ} {a : ZMod q} {x C σ : ℝ}
    (hx : 2 ≤ x)
    (h : ∀ t ∈ Icc 2 x, |thetaAP q a t - t / q.totient| ≤ C * t ^ σ * Real.log t ^ 2) :
    |∫ t in 2..x, (thetaAP q a t - t / q.totient) / (t * Real.log t ^ 2)| ≤
      C * (if σ = 0 then Real.log (x / 2) else (x ^ σ - 2 ^ σ) / σ) := by
  have hi : 0 ∉ uIcc (2 : ℝ) x := by
    rw [uIcc_of_le hx]
    exact fun h0 ↦ two_pos.not_ge h0.1
  rw [← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le hx (g := fun t ↦ C * t ^ (σ - 1))
    (ae_of_all _ fun t ht ↦ ?_)
    ((intervalIntegral.intervalIntegrable_rpow (.inr hi)).const_mul C)).trans_eq ?_
  · have ht₀ := two_pos.trans ht.1
    have hl := Real.log_pos (one_lt_two.trans ht.1)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (show 0 < t * Real.log t ^ 2 by positivity),
      div_le_iff₀ (by positivity), Real.rpow_sub_one ht₀.ne', ← mul_div_assoc, ← mul_assoc,
      div_mul_cancel₀ _ ht₀.ne']
    exact h t ⟨ht.1.le, ht.2⟩
  · rw [intervalIntegral.integral_const_mul]
    split_ifs with hσ
    · subst σ
      simp only [zero_sub, Real.rpow_neg_one, integral_inv hi]
    · rw [integral_rpow (.inr ⟨by simpa using hσ, hi⟩), sub_add_cancel]

/-- After subtracting the logarithmically weighted error, the remaining prime-count
error saves a full logarithm for each fixed positive exponent. The integral bound also
covers zero and negative exponents. -/
theorem abs_primeCountAP_error_sub_thetaAP_error_div_log_le
    {q : ℕ} {a : ZMod q} {x C σ : ℝ} (hx : 2 ≤ x)
    (h : ∀ t ∈ Icc 2 x, |thetaAP q a t - t / q.totient| ≤ C * t ^ σ * Real.log t ^ 2) :
    |(primeCountAP q a x : ℝ) - logIntegral x / q.totient -
      (thetaAP q a x - x / q.totient) / Real.log x| ≤
        2 / q.totient / Real.log 2 +
          C * (if σ = 0 then Real.log (x / 2) else (x ^ σ - 2 ^ σ) / σ) := by
  rw [primeCountAP_sub_logIntegral_div_totient_sub_eq q a hx]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg (show (0 : ℝ) ≤ 2 / q.totient / Real.log 2 by positivity)]
  exact add_le_add_right (abs_thetaAP_error_integral_le hx h) _

/-- Removing the prime powers costs at most four times the same error scale. -/
theorem abs_thetaAP_sub_div_totient_le_of_abs_psiAP_sub_le
    {q : ℕ} {a : ZMod q} {x C σ : ℝ} (hx : 2 ≤ x) (hσ : 1 / 2 ≤ σ)
    (h : |psiAP q a x - x / q.totient| ≤ C * x ^ σ * Real.log x ^ 2) :
    |thetaAP q a x - x / q.totient| ≤ (C + 4) * x ^ σ * Real.log x ^ 2 := by
  have hx₁ := one_lt_two.le.trans hx
  have hgap := (psiAP_sub_thetaAP_le q a x).trans (psi_sub_theta_le hx₁)
  have hs : √x ≤ x ^ σ := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hx₁ hσ
  have hl := Real.one_half_le_log_of_two_le hx
  have hlog : 2 * Real.log x ≤ 4 * Real.log x ^ 2 := by nlinarith
  have hg : 2 * √x * Real.log x ≤ 4 * x ^ σ * Real.log x ^ 2 := by
    have hp := Real.rpow_nonneg (zero_le_one.trans hx₁) σ
    linarith [mul_le_mul_of_nonneg_right hs (Real.log_nonneg hx₁),
      mul_le_mul_of_nonneg_left hlog hp]
  rw [abs_le] at h ⊢
  constructor <;> linarith [thetaAP_le_psiAP q a x]

private theorem lower_endpoint_le (q : ℕ) : (2 : ℝ) / q.totient / Real.log 2 ≤ 4 := by
  by_cases h : q.totient = 0
  · simp [h]
  have hq : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
  rw [div_le_iff₀ (Real.log_pos one_lt_two)]
  linarith [div_le_self two_pos.le hq, Real.one_half_le_log_of_two_le (le_refl 2)]

/-- A power error in `θ` yields a one-logarithm saving for the ordinary prime
count. A constant majorant on the interval keeps the bound uniform down to exponent zero. -/
theorem abs_primeCountAP_sub_logIntegral_div_totient_le_of_abs_thetaAP_sub_le
    {q : ℕ} {a : ZMod q} {x C σ : ℝ} (hx : 2 ≤ x) (hσ : 0 ≤ σ)
    (h : ∀ t ∈ Icc 2 x, |thetaAP q a t - t / q.totient| ≤ C * t ^ σ * Real.log t ^ 2) :
    |(primeCountAP q a x : ℝ) - logIntegral x / q.totient| ≤
      (2 * C + 8) * x ^ σ * Real.log x := by
  have hx₁ := one_lt_two.trans_le hx
  have hp := Real.one_le_rpow hx₁.le hσ
  have hC : 0 ≤ C := by
    have hn := (abs_nonneg _).trans (h 2 ⟨le_rfl, hx⟩)
    rw [mul_assoc] at hn
    exact nonneg_of_mul_nonneg_left hn (by positivity)
  have hl := Real.one_half_le_log_of_two_le hx
  have hb : |(thetaAP q a x - x / q.totient) / Real.log x| ≤ C * x ^ σ * Real.log x := by
    rw [abs_div, abs_of_pos (Real.log_pos hx₁), div_le_iff₀ (Real.log_pos hx₁), mul_assoc,
      ← pow_two]
    exact h x ⟨hx, le_rfl⟩
  have hi := abs_primeCountAP_error_sub_thetaAP_error_div_log_le
    (q := q) (a := a) (C := C * x ^ σ) (σ := 0) hx (by
      intro t ht
      rw [Real.rpow_zero, mul_one]
      exact (h t ht).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (two_pos.le.trans ht.1) ht.2 hσ) hC) (sq_nonneg _)))
  rw [ite_eq_left rfl, Real.log_div (two_pos.trans_le hx).ne' two_ne_zero] at hi
  rw [abs_le] at hb hi ⊢
  have hlog := le_mul_of_one_le_left (Real.log_pos hx₁).le hp
  have hlow : 0 ≤ C * x ^ σ * Real.log 2 := by positivity
  constructor <;> linarith [lower_endpoint_le q]

/-- The direct finite-interval transfer from a progression estimate for `ψ` to an
estimate for the number of primes, uniform in the modulus, residue and exponent. -/
theorem abs_primeCountAP_sub_logIntegral_div_totient_le_of_abs_psiAP_sub_le
    {q : ℕ} {a : ZMod q} {x C σ : ℝ} (hx : 2 ≤ x) (hσ : 1 / 2 ≤ σ)
    (h : ∀ t ∈ Icc 2 x, |psiAP q a t - t / q.totient| ≤ C * t ^ σ * Real.log t ^ 2) :
    |(primeCountAP q a x : ℝ) - logIntegral x / q.totient| ≤
      (2 * C + 16) * x ^ σ * Real.log x := by
  rw [show 2 * C + 16 = 2 * (C + 4) + 8 by ring]
  exact abs_primeCountAP_sub_logIntegral_div_totient_le_of_abs_thetaAP_sub_le hx
    (by linarith) fun t ht ↦ abs_thetaAP_sub_div_totient_le_of_abs_psiAP_sub_le ht.1 hσ (h t ht)

end Chebyshev
