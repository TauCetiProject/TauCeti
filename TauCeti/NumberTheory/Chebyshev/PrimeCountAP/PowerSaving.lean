/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Chebyshev.AbelSummation
import TauCeti.Analysis.SpecialFunctions.Log.TwoAdd

/-!
# Power-scale errors for prime counts in arithmetic progressions

Center Abel summation at any constant density `d` and start at any `u > 1`.
The discrepancy at `u` is the only contribution needed from below the cutoff.
Integrating a `C t^σ log² t` envelope for the weighted prime error gives the
difference of two powers, or a logarithm when `σ = 0`. Using a constant majorant
also gives a bound uniform down to exponent zero.

For the prime-power sum, the ordinary count saves a logarithm for `σ ≥ 1/2`.
Subtracting the normalized prime-power error saves a second logarithm. At the
usual density `1 / φ(q)` and starting point two we give uniform numerical constants.
-/

public section

open MeasureTheory Set
open scoped Chebyshev

namespace Chebyshev

open TauCeti.Real (logIntegral)

private theorem abs_thetaAP_error_integral_le {q : ℕ} {a : ZMod q} {u x d C σ : ℝ}
    (hu : 1 < u) (hx : u ≤ x)
    (h : ∀ t ∈ Ioo u x, |thetaAP q a t - d * t| ≤ C * t ^ σ * Real.log t ^ 2) :
    |∫ t in u..x, (thetaAP q a t - d * t) / (t * Real.log t ^ 2)| ≤
      C * (if σ = 0 then Real.log (x / u) else (x ^ σ - u ^ σ) / σ) := by
  have hu₀ := zero_lt_one.trans hu
  have hi : 0 ∉ uIcc u x := by
    rw [uIcc_of_le hx]
    exact fun h0 ↦ hu₀.not_ge h0.1
  rw [← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le hx (g := fun t ↦ C * t ^ (σ - 1))
    ?_
    ((intervalIntegral.intervalIntegrable_rpow (.inr hi)).const_mul C)).trans_eq ?_
  · filter_upwards [volume.ae_ne x] with t hne ht
    have ht₀ := hu₀.trans ht.1
    have hl := Real.log_pos (hu.trans ht.1)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (show 0 < t * Real.log t ^ 2 by positivity),
      div_le_iff₀ (by positivity)]
    refine (h t ⟨ht.1, ht.2.lt_of_ne hne⟩).trans_eq ?_
    rw [Real.rpow_sub_one ht₀.ne']
    field_simp
  · rw [intervalIntegral.integral_const_mul]
    split_ifs with hσ
    · subst σ
      simp only [zero_sub, Real.rpow_neg_one, integral_inv hi]
    · rw [integral_rpow (.inr ⟨by simpa using hσ, hi⟩), sub_add_cancel]

/-- After subtracting the logarithmically weighted error, the remaining prime-count
error is bounded by the initial discrepancy and an integral. The bound covers
zero and negative exponents. The error estimate is needed only in the open interval. -/
theorem abs_primeCountAP_error_sub_thetaAP_error_div_log_le
    {q : ℕ} {a : ZMod q} {u x d C σ : ℝ} (hu : 1 < u) (hx : u ≤ x)
    (h : ∀ t ∈ Ioo u x, |thetaAP q a t - d * t| ≤ C * t ^ σ * Real.log t ^ 2) :
    |(primeCountAP q a x : ℝ) - d * logIntegral x - (thetaAP q a x - d * x) / Real.log x| ≤
      |(primeCountAP q a u : ℝ) - d * logIntegral u - (thetaAP q a u - d * u) / Real.log u| +
        C * (if σ = 0 then Real.log (x / u) else (x ^ σ - u ^ σ) / σ) := by
  rw [primeCountAP_sub_mul_logIntegral_sub_eq q a d hu (hu.trans_le hx)]
  exact (abs_add_le _ _).trans (add_le_add_right (abs_thetaAP_error_integral_le hu hx h) _)

/-- A power error in `θ` yields a one-logarithm saving for the ordinary prime
count. A constant majorant keeps the bound uniform down to exponent zero. -/
theorem abs_primeCountAP_sub_mul_logIntegral_le_of_abs_thetaAP_sub_le
    {q : ℕ} {a : ZMod q} {u x d C σ : ℝ} (hu : 1 < u) (hx : u ≤ x) (hσ : 0 ≤ σ)
    (h : ∀ t ∈ Icc u x, |thetaAP q a t - d * t| ≤ C * t ^ σ * Real.log t ^ 2) :
    |(primeCountAP q a x : ℝ) - d * logIntegral x| ≤
      |(primeCountAP q a u : ℝ) - d * logIntegral u - (thetaAP q a u - d * u) / Real.log u| +
        2 * C * x ^ σ * Real.log x := by
  have hx₁ := hu.trans_le hx
  have hlu := Real.log_pos hu
  have hC : 0 ≤ C := by
    have hn := (abs_nonneg _).trans (h u ⟨le_rfl, hx⟩)
    rw [mul_assoc] at hn
    exact nonneg_of_mul_nonneg_left hn (by positivity)
  have hb : |(thetaAP q a x - d * x) / Real.log x| ≤ C * x ^ σ * Real.log x := by
    rw [abs_div, abs_of_pos (Real.log_pos hx₁), div_le_iff₀ (Real.log_pos hx₁), mul_assoc,
      ← pow_two]
    exact h x ⟨hx, le_rfl⟩
  have hi := abs_primeCountAP_error_sub_thetaAP_error_div_log_le
    (q := q) (a := a) (d := d) (C := C * x ^ σ) (σ := 0) hu hx (by
      intro t ht
      rw [Real.rpow_zero, mul_one]
      exact (h t (Ioo_subset_Icc_self ht)).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow ((zero_lt_one.trans hu).le.trans ht.1.le) ht.2.le hσ) hC)
        (sq_nonneg _)))
  rw [ite_eq_left rfl, Real.log_div (zero_lt_one.trans hx₁).ne' (zero_lt_one.trans hu).ne'] at hi
  rw [abs_le] at hb hi ⊢
  have hlow : 0 ≤ C * x ^ σ * Real.log u := by positivity
  constructor <;> linarith only [hb, hi, hlow]

/-- A `ψ` estimate yields both a bound for the unweighted error and a sharper
remainder after subtracting the normalized `ψ` error. Only the discrepancy at
the chosen cutoff `u` depends on earlier primes. -/
theorem abs_primeCountAP_errors_le_of_abs_psiAP_sub_le
    {q : ℕ} {a : ZMod q} {u x d C σ : ℝ} (hu : 1 < u) (hx : u ≤ x)
    (h : ∀ t ∈ Icc u x, |psiAP q a t - d * t| ≤ C * t ^ σ * Real.log t ^ 2) :
    let R := |(primeCountAP q a u : ℝ) - d * logIntegral u - (thetaAP q a u - d * u) / Real.log u|
    let s := max σ (1 / 2)
    |(primeCountAP q a x : ℝ) - d * logIntegral x| ≤ R + (2 * C + 8) * x ^ s * Real.log x ∧
    |(primeCountAP q a x : ℝ) - d * logIntegral x - (psiAP q a x - d * x) / Real.log x| ≤
      R + (2 * C + 10) * x ^ s := by
  intro R s
  have hs : 1 / 2 ≤ s := le_max_right _ _
  have hp : 0 < s := by linarith
  have hx₁ := hu.trans_le hx
  have hθ (t : ℝ) (ht : t ∈ Icc u x) :
      |thetaAP q a t - d * t| ≤ (C + 4) * t ^ s * Real.log t ^ 2 :=
    abs_thetaAP_sub_le_of_abs_psiAP_sub_le (hu.le.trans ht.1) (h t ht)
  constructor
  · rw [show 2 * C + 8 = 2 * (C + 4) by ring]
    exact abs_primeCountAP_sub_mul_logIntegral_le_of_abs_thetaAP_sub_le hu hx hp.le hθ
  have ht := abs_primeCountAP_error_sub_thetaAP_error_div_log_le hu hx
    (fun t h ↦ hθ t (Ioo_subset_Icc_self h))
  rw [ite_eq_right hp.ne'] at ht
  have hC : 0 ≤ C + 4 := by
    have hn := (abs_nonneg _).trans (hθ x ⟨hx, le_rfl⟩)
    have hl := Real.log_pos hx₁
    rw [mul_assoc] at hn
    exact nonneg_of_mul_nonneg_left hn (by positivity)
  have hi : (x ^ s - u ^ s) / s ≤ 2 * x ^ s := by
    rw [div_le_iff₀ hp]
    nlinarith [Real.rpow_nonneg (zero_lt_one.trans hu).le s, Real.one_le_rpow hx₁.le hp.le]
  have hg : |(psiAP q a x - d * x) / Real.log x -
      (thetaAP q a x - d * x) / Real.log x| ≤ 2 * x ^ s := by
    rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos (Real.log_pos hx₁),
      div_le_iff₀ (Real.log_pos hx₁)]
    exact abs_psiAP_sub_thetaAP_le q a hx₁.le hs
  rw [abs_le] at ht hg ⊢
  unfold R
  constructor <;> linarith only [hg, ht, mul_le_mul_of_nonneg_left hi hC]

/-- For the usual density, starting at two makes both constants uniform in
the modulus, residue class and exponent. -/
theorem abs_primeCountAP_errors_div_totient_le_of_abs_psiAP_sub_le
    {q : ℕ} {a : ZMod q} {x C σ : ℝ} (hx : 2 ≤ x)
    (h : ∀ t ∈ Icc 2 x, |psiAP q a t - t / q.totient| ≤ C * t ^ σ * Real.log t ^ 2) :
    |(primeCountAP q a x : ℝ) - logIntegral x / q.totient| ≤
      (2 * C + 16) * x ^ max σ (1 / 2) * Real.log x ∧
    |(primeCountAP q a x : ℝ) - logIntegral x / q.totient -
      (psiAP q a x - x / q.totient) / Real.log x| ≤ (2 * C + 14) * x ^ max σ (1 / 2) := by
  have hd (t : ℝ) : 1 / (q.totient : ℝ) * t = t / q.totient := by ring
  have hh := abs_primeCountAP_errors_le_of_abs_psiAP_sub_le
    (q := q) (a := a) (d := 1 / q.totient) (C := C) (σ := σ) one_lt_two hx
    (by simpa only [hd] using h)
  dsimp only at hh
  rw [primeCountAP_sub_mul_logIntegral_sub_two, mul_one_div,
    abs_of_nonneg (show 0 ≤ (2 : ℝ) / q.totient / Real.log 2 by positivity),
    hd, hd] at hh
  have hp := Real.one_le_rpow (one_lt_two.le.trans hx)
    (le_trans (by norm_num : (0 : ℝ) ≤ 1 / 2) (le_max_right σ _))
  have hl := le_mul_of_one_le_left (Real.log_nonneg (one_lt_two.le.trans hx)) hp
  constructor <;> linarith only [hh, hp, hl, Real.one_half_le_log_of_two_le hx,
    Real.two_div_natCast_div_log_two_le q.totient]

open Asymptotics Filter in
/-- **Prime counts in a progression from the prime-power error.** The unweighted
count saves a logarithm. Subtracting the normalized prime-power error saves a
second logarithm. The density may be zero and the input estimate only needs
to hold eventually. -/
theorem primeCountAP_sub_mul_logIntegral_isBigO_of_psiAP_sub_mul
    {q : ℕ} {a : ZMod q} {σ d : ℝ}
    (h : (fun x ↦ psiAP q a x - d * x) =O[atTop] (fun x ↦ x ^ σ * Real.log x ^ 2)) :
    (fun x ↦ (primeCountAP q a x : ℝ) - d * logIntegral x) =O[atTop]
      (fun x ↦ x ^ max σ (1 / 2) * Real.log x) ∧
    (fun x ↦ (primeCountAP q a x : ℝ) - d * logIntegral x -
      (psiAP q a x - d * x) / Real.log x) =O[atTop] (fun x ↦ x ^ max σ (1 / 2)) := by
  obtain ⟨C, hc⟩ := isBigO_iff.mp h
  obtain ⟨v, hv⟩ := eventually_atTop.1 hc
  let u := max v 2
  have hu : 2 ≤ u := le_max_right _ _
  let R := |(primeCountAP q a u : ℝ) - d * logIntegral u - (thetaAP q a u - d * u) / Real.log u|
  have hr : 0 ≤ R := abs_nonneg _
  let s := max σ (1 / 2)
  have hs : 0 ≤ s := le_trans (by norm_num) (le_max_right _ _)
  have he (x : ℝ) (hx : u ≤ x) :
      |(primeCountAP q a x : ℝ) - d * logIntegral x| ≤ R + (2 * C + 8) * x ^ s * Real.log x ∧
      |(primeCountAP q a x : ℝ) - d * logIntegral x - (psiAP q a x - d * x) / Real.log x| ≤
        R + (2 * C + 10) * x ^ s := by
    refine abs_primeCountAP_errors_le_of_abs_psiAP_sub_le (σ := σ)
      (one_lt_two.trans_le hu) hx fun t ht ↦ ?_
    have hb := hv t ((le_max_left _ _).trans ht.1)
    have ht₀ := two_pos.trans_le (hu.trans ht.1)
    rwa [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), ← mul_assoc] at hb
  have hp (x : ℝ) (hx : u ≤ x) := Real.one_le_rpow (one_lt_two.le.trans (hu.trans hx)) hs
  constructor
  · refine isBigO_iff.mpr ⟨2 * R + (2 * C + 8), ?_⟩
    filter_upwards [eventually_ge_atTop u] with x hx
    have hl := Real.one_half_le_log_of_two_le (hu.trans hx)
    have hx₁ := one_lt_two.trans_le (hu.trans hx)
    have hlog := hl.trans (le_mul_of_one_le_left (Real.log_pos hx₁).le (hp x hx))
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by have := Real.log_pos hx₁; positivity)]
    linarith only [(he x hx).1, mul_le_mul_of_nonneg_left hlog hr]
  · refine isBigO_iff.mpr ⟨R + (2 * C + 10), ?_⟩
    filter_upwards [eventually_ge_atTop u] with x hx
    have hx₀ := two_pos.trans_le (hu.trans hx)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    linarith only [(he x hx).2, le_mul_of_one_le_right hr (hp x hx)]

end Chebyshev
