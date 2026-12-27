/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Chebyshev.AbelSummation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.SpecialFunctions.Log.TwoAdd
import TauCeti.Analysis.Asymptotics.Lemmas

/-!
# Power-scale errors for prime counts in arithmetic progressions

Center Abel summation by the density `1 / φ(q)`. The prime at two cancels even when
the class contains the prime two. Given an error of size `C t^σ log² t` in the weighted
prime count, integrate `C t^(σ - 1)` exactly. In particular the difference between the
ordinary counting error and the weighted error divided by the logarithm is bounded on
the smaller scale `x^σ`, uniformly in `σ ≥ 1/2`. At `σ = 0` the integral becomes a logarithm.
Applying this case with a constant envelope also gives a uniform bound for every `σ ≥ 0`.

The same leading term can be written with the prime-power sum `ψ` in place of `θ`:
if the `ψ` error is `O(x^σ log² x)`, the difference between the prime-count error and
the `ψ` error divided by `log x` is `O(x^σ)` for `σ ≥ 1/2`.
-/

public section

open MeasureTheory Set
open scoped Chebyshev

namespace Chebyshev

open TauCeti.Real (logIntegral)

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
      div_le_iff₀ (by positivity)]
    refine (h t ⟨ht.1.le, ht.2⟩).trans_eq ?_
    rw [Real.rpow_sub_one ht₀.ne']
    field_simp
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
  rw [primeCountAP_sub_logIntegral_div_totient_sub_eq q a (one_lt_two.trans_le hx)]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg (show (0 : ℝ) ≤ 2 / q.totient / Real.log 2 by positivity)]
  exact add_le_add_right (abs_thetaAP_error_integral_le hx h) _

/-- Removing the prime powers costs a square-root term, absorbed by the input power
when the exponent is at least one half. -/
theorem abs_thetaAP_sub_div_totient_le_of_abs_psiAP_sub_le
    {q : ℕ} {a : ZMod q} {x C σ : ℝ} (hx : 2 ≤ x)
    (h : |psiAP q a x - x / q.totient| ≤ C * x ^ σ * Real.log x ^ 2) :
    |thetaAP q a x - x / q.totient| ≤ (C + 4) * x ^ max σ (1 / 2) * Real.log x ^ 2 := by
  let s := max σ (1 / 2)
  have hσ : 1 / 2 ≤ s := le_max_right _ _
  have hx₁ := one_lt_two.le.trans hx
  have hgap := (psiAP_sub_thetaAP_le q a x).trans (psi_sub_theta_le hx₁)
  have hn := (abs_nonneg _).trans h
  rw [mul_assoc] at hn
  have hxlog := Real.log_pos (one_lt_two.trans_le hx)
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left hn (by positivity)
  have hu := h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hx₁ (show σ ≤ s from le_max_left _ _)) hC) (sq_nonneg _))
  have hs : √x ≤ x ^ s := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hx₁ hσ
  have hl := Real.one_half_le_log_of_two_le hx
  have hlog : 2 * Real.log x ≤ 4 * Real.log x ^ 2 := by nlinarith
  have hg : 2 * √x * Real.log x ≤ 4 * x ^ s * Real.log x ^ 2 := by
    have hp := Real.rpow_nonneg (zero_le_one.trans hx₁) s
    linarith [mul_le_mul_of_nonneg_right hs (Real.log_nonneg hx₁),
      mul_le_mul_of_nonneg_left hlog hp]
  rw [abs_le] at hu ⊢
  constructor <;> linarith [thetaAP_le_psiAP q a x]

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
  constructor <;> linarith [Real.two_div_natCast_div_log_two_le q.totient]

/-- The direct finite-interval transfer from a progression estimate for `ψ` to an
estimate for the number of primes, uniform in the modulus, residue and exponent. -/
theorem abs_primeCountAP_sub_logIntegral_div_totient_le_of_abs_psiAP_sub_le
    {q : ℕ} {a : ZMod q} {x C σ : ℝ} (hx : 2 ≤ x)
    (h : ∀ t ∈ Icc 2 x, |psiAP q a t - t / q.totient| ≤ C * t ^ σ * Real.log t ^ 2) :
    |(primeCountAP q a x : ℝ) - logIntegral x / q.totient| ≤
      (2 * C + 16) * x ^ max σ (1 / 2) * Real.log x := by
  rw [show 2 * C + 16 = 2 * (C + 4) + 8 by ring]
  exact abs_primeCountAP_sub_logIntegral_div_totient_le_of_abs_thetaAP_sub_le hx
    (le_trans (by norm_num) (le_max_right _ _)) fun t ht ↦
      abs_thetaAP_sub_div_totient_le_of_abs_psiAP_sub_le ht.1 (h t ht)

/-- The error for prime powers divided by the logarithm gives the leading term in
the ordinary counting error, with a uniform remainder one logarithm smaller for
`σ ≥ 1/2`. The square-root contribution is explicit for smaller exponents. -/
theorem abs_primeCountAP_error_sub_psiAP_error_div_log_le
    {q : ℕ} {a : ZMod q} {x C σ : ℝ} (hx : 2 ≤ x)
    (h : ∀ t ∈ Icc 2 x, |psiAP q a t - t / q.totient| ≤ C * t ^ σ * Real.log t ^ 2) :
    |(primeCountAP q a x : ℝ) - logIntegral x / q.totient -
      (psiAP q a x - x / q.totient) / Real.log x| ≤
        (2 * C + 14) * x ^ max σ (1 / 2) := by
  let s := max σ (1 / 2)
  have hs : 1 / 2 ≤ s := le_max_right _ _
  have hp : 0 < s := by linarith
  have hx₁ := one_lt_two.trans_le hx
  have ht := abs_primeCountAP_error_sub_thetaAP_error_div_log_le
    (q := q) (a := a) (C := C + 4) (σ := s) hx fun t ht ↦
      abs_thetaAP_sub_div_totient_le_of_abs_psiAP_sub_le ht.1 (h t ht)
  rw [ite_eq_right hp.ne'] at ht
  have hC : 0 ≤ C := by
    have hn := (abs_nonneg _).trans (h 2 ⟨le_rfl, hx⟩)
    rw [mul_assoc] at hn
    exact nonneg_of_mul_nonneg_left hn (by positivity)
  have hxpow := Real.one_le_rpow hx₁.le hp.le
  have hi : (x ^ s - 2 ^ s) / s ≤ 2 * x ^ s := by
    rw [div_le_iff₀ hp]
    nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) s]
  have hg : (psiAP q a x - x / q.totient) / Real.log x -
      (thetaAP q a x - x / q.totient) / Real.log x ≤ 2 * x ^ s := by
    rw [← sub_div, sub_sub_sub_cancel_right, div_le_iff₀ (Real.log_pos hx₁)]
    refine ((psiAP_sub_thetaAP_le q a x).trans (psi_sub_theta_le hx₁.le)).trans ?_
    rw [Real.sqrt_eq_rpow]
    gcongr <;> first | exact (Real.log_pos hx₁).le | exact hx₁.le
  have hl := div_le_div_of_nonneg_right
    (show thetaAP q a x - x / q.totient ≤ psiAP q a x - x / q.totient by
      linarith [thetaAP_le_psiAP q a x])
    (Real.log_pos hx₁).le
  rw [abs_le] at ht ⊢
  constructor <;> linarith [Real.two_div_natCast_div_log_two_le q.totient,
    mul_le_mul_of_nonneg_left hi (show 0 ≤ C + 4 by positivity)]

open Asymptotics Filter in
/-- **Prime counts in a progression from the prime-power error.** The ordinary
count saves a logarithm. Subtracting the normalized prime-power error saves a
second logarithm. This includes the square-root scale at `σ = 1/2`. -/
theorem primeCountAP_sub_logIntegral_div_totient_isBigO_of_psiAP_sub_div_totient
    {q : ℕ} {a : ZMod q} {σ : ℝ}
    (h : (fun x ↦ psiAP q a x - x / q.totient) =O[atTop]
      (fun x ↦ x ^ σ * Real.log x ^ 2)) :
    (fun x ↦ (primeCountAP q a x : ℝ) - logIntegral x / q.totient) =O[atTop]
      (fun x ↦ x ^ max σ (1 / 2) * Real.log x) ∧
    (fun x ↦ (primeCountAP q a x : ℝ) - logIntegral x / q.totient -
      (psiAP q a x - x / q.totient) / Real.log x) =O[atTop]
      (fun x ↦ x ^ max σ (1 / 2)) := by
  let s := max σ (1 / 2)
  have hs : 1 / 2 ≤ s := le_max_right _ _
  have h' : (fun x ↦ psiAP q a x - x / q.totient) =O[atTop]
      (fun x ↦ x ^ s * Real.log x ^ 2) := by
    refine h.trans (isBigO_iff.mpr ⟨1, ?_⟩)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hx (le_max_left _ _)) (sq_nonneg _)
  have hl (b : ℝ) : ∃ c > 0, ∀ x ∈ Icc 2 b, c ≤ ‖x ^ s * Real.log x ^ 2‖ := by
    refine ⟨1 / 4, by norm_num, fun x hx ↦ ?_⟩
    have hp := Real.one_le_rpow (one_lt_two.le.trans hx.1) (show 0 ≤ s by linarith)
    rw [Real.norm_of_nonneg (by positivity)]
    exact le_trans (by nlinarith [Real.one_half_le_log_of_two_le hx.1])
      (le_mul_of_one_le_left (sq_nonneg _) hp)
  have hu (b : ℝ) : ∃ B, ∀ x ∈ Icc 2 b, ‖psiAP q a x - x / q.totient‖ ≤ B := by
    refine ⟨psiAP q a b + b / q.totient, fun x hx ↦ ?_⟩
    apply (norm_sub_le _ _).trans
    rw [Real.norm_of_nonneg (psiAP_nonneg _ _ _),
      Real.norm_of_nonneg (div_nonneg (two_pos.le.trans hx.1) (by positivity))]
    exact add_le_add (psiAP_mono _ _ hx.2) (div_le_div_of_nonneg_right hx.2 (by positivity))
  obtain ⟨C, hc⟩ := isBigO_principal.mp (h'.isBigO_principal_Ici hl hu)
  have he (x : ℝ) (hx : 2 ≤ x) :
      |psiAP q a x - x / q.totient| ≤ C * x ^ s * Real.log x ^ 2 := by
    have hb := hc x hx
    rwa [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), ← mul_assoc] at hb
  constructor
  · refine isBigO_iff.mpr ⟨2 * C + 16, ?_⟩
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    have hlx := Real.log_pos (one_lt_two.trans_le hx)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), ← mul_assoc]
    simpa only [max_eq_left hs] using
      abs_primeCountAP_sub_logIntegral_div_totient_le_of_abs_psiAP_sub_le hx fun t ht ↦ he t ht.1
  · refine isBigO_iff.mpr ⟨2 * C + 14, ?_⟩
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    simpa only [max_eq_left hs] using
      abs_primeCountAP_error_sub_psiAP_error_div_log_le hx fun t ht ↦ he t ht.1

end Chebyshev
