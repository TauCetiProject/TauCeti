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
the smaller scale `x^σ`, uniformly in `σ ≥ 1/2`. We also give the direct transfer from
a prime-power estimate on the finite interval up to the cutoff.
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
    (hx : 2 ≤ x) (hσ : 0 < σ)
    (h : ∀ t ∈ Icc 2 x, |thetaAP q a t - t / q.totient| ≤ C * t ^ σ * Real.log t ^ 2) :
    |∫ t in 2..x, (thetaAP q a t - t / q.totient) / (t * Real.log t ^ 2)| ≤
      C * ((x ^ σ - 2 ^ σ) / σ) := by
  have hi : -1 < σ - 1 := by linarith
  rw [← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le hx (g := fun t ↦ C * t ^ (σ - 1))
    (ae_of_all _ fun t ht ↦ ?_)
    ((intervalIntegral.intervalIntegrable_rpow' hi).const_mul C)).trans_eq ?_
  · have ht₀ := two_pos.trans ht.1
    have hl := Real.log_pos (one_lt_two.trans ht.1)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (show 0 < t * Real.log t ^ 2 by positivity),
      div_le_iff₀ (by positivity), Real.rpow_sub_one ht₀.ne', ← mul_div_assoc, ← mul_assoc,
      div_mul_cancel₀ _ ht₀.ne']
    exact h t ⟨ht.1.le, ht.2⟩
  · rw [intervalIntegral.integral_const_mul, integral_rpow (.inl hi), sub_add_cancel]

/-- After subtracting the logarithmically weighted error, the remaining prime-count
error saves a full logarithm. The precise bound works for every positive exponent. -/
theorem abs_primeCountAP_error_sub_thetaAP_error_div_log_le
    {q : ℕ} {a : ZMod q} {x C σ : ℝ} (hx : 2 ≤ x) (hσ : 0 < σ)
    (h : ∀ t ∈ Icc 2 x, |thetaAP q a t - t / q.totient| ≤ C * t ^ σ * Real.log t ^ 2) :
    |(primeCountAP q a x : ℝ) - logIntegral x / q.totient -
      (thetaAP q a x - x / q.totient) / Real.log x| ≤
        2 / q.totient / Real.log 2 + C * ((x ^ σ - 2 ^ σ) / σ) := by
  rw [primeCountAP_sub_logIntegral_div_totient_sub_eq q a hx]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg (show (0 : ℝ) ≤ 2 / q.totient / Real.log 2 by positivity)]
  exact add_le_add_right (abs_thetaAP_error_integral_le hx hσ h) _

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

/-- A square-root or larger power error in `θ` yields a one-logarithm saving for
the ordinary prime count. The same constant works for every exponent at least a half. -/
theorem abs_primeCountAP_sub_logIntegral_div_totient_le_of_abs_thetaAP_sub_le
    {q : ℕ} {a : ZMod q} {x C σ : ℝ} (hx : 2 ≤ x) (hσ : 1 / 2 ≤ σ) (hC : 0 ≤ C)
    (h : ∀ t ∈ Icc 2 x, |thetaAP q a t - t / q.totient| ≤ C * t ^ σ * Real.log t ^ 2) :
    |(primeCountAP q a x : ℝ) - logIntegral x / q.totient| ≤
      (5 * C + 8) * x ^ σ * Real.log x := by
  have hσ₀ : 0 < σ := by linarith
  have hx₁ := one_lt_two.trans_le hx
  have hp := Real.one_le_rpow hx₁.le hσ₀.le
  have hl := Real.one_half_le_log_of_two_le hx
  have hb : |(thetaAP q a x - x / q.totient) / Real.log x| ≤ C * x ^ σ * Real.log x := by
    rw [abs_div, abs_of_pos (Real.log_pos hx₁), div_le_iff₀ (Real.log_pos hx₁), mul_assoc,
      ← pow_two]
    exact h x ⟨hx, le_rfl⟩
  have hi := abs_primeCountAP_error_sub_thetaAP_error_div_log_le hx hσ₀ h
  have hd : (x ^ σ - 2 ^ σ) / σ ≤ 2 * x ^ σ := by
    rw [div_le_iff₀ hσ₀]
    have : 0 ≤ (2 : ℝ) ^ σ := by positivity
    nlinarith
  rw [abs_le] at hb hi ⊢
  have hp₀ := zero_le_one.trans hp
  have h1 := mul_le_mul_of_nonneg_left hl hp₀
  have h2 := mul_le_mul_of_nonneg_left hl (mul_nonneg hC hp₀)
  constructor <;> linarith [lower_endpoint_le q, mul_le_mul_of_nonneg_left hd hC]

/-- The direct finite-interval transfer from a progression estimate for `ψ` to an
estimate for the number of primes, uniform in the modulus, residue and exponent. -/
theorem abs_primeCountAP_sub_logIntegral_div_totient_le_of_abs_psiAP_sub_le
    {q : ℕ} {a : ZMod q} {x C σ : ℝ} (hx : 2 ≤ x) (hσ : 1 / 2 ≤ σ) (hC : 0 ≤ C)
    (h : ∀ t ∈ Icc 2 x, |psiAP q a t - t / q.totient| ≤ C * t ^ σ * Real.log t ^ 2) :
    |(primeCountAP q a x : ℝ) - logIntegral x / q.totient| ≤
      (5 * C + 28) * x ^ σ * Real.log x := by
  rw [show 5 * C + 28 = 5 * (C + 4) + 8 by ring]
  exact abs_primeCountAP_sub_logIntegral_div_totient_le_of_abs_thetaAP_sub_le hx hσ
    (by positivity) fun t ht ↦ abs_thetaAP_sub_div_totient_le_of_abs_psiAP_sub_le ht.1 hσ (h t ht)

end Chebyshev
