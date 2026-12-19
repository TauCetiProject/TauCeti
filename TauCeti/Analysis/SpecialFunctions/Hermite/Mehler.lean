/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.Polynomial.Hermite.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.RingTheory.Polynomial.Tower
import TauCeti.Analysis.SpecialFunctions.Hermite.Bound
import TauCeti.Analysis.SpecialFunctions.Hermite.FourierIntegral
import TauCeti.RingTheory.Polynomial.Hermite.GeneratingFunction

/-!
# Mehler's formula for the probabilists' Hermite polynomials

For real `x`, `y` and `|ρ| < 1`, Mehler's formula sums the bilinear generating series of the
probabilists' Hermite polynomials `Heₙ = Polynomial.hermite n`:

  `∑ₙ Heₙ(x) Heₙ(y) ρⁿ / n! = (1 - ρ²)^(-1/2) exp (-(ρ² x² - 2 ρ x y + ρ² y²) / (2 (1 - ρ²)))`,

and the series converges absolutely. For real `ρ`, the right side, as a function of `y`, is
the density of the law of `ρ x + √(1 - ρ²) Z`, `Z` a standard Gaussian, with respect to the
standard Gaussian law. With `ρ = e^(-t)` this is the transition density of the
Ornstein–Uhlenbeck semigroup at time `t`, and Mehler's formula is its expansion in the Hermite
polynomials, the eigenfunctions of that semigroup. The formula holds for complex `ρ` in the open
unit disc, with the principal branch of the power.

## Main statements

* `TauCeti.hasSum_aeval_hermite_mul_aeval_hermite_mul_pow_div_factorial_of_norm_lt_one`:
  Mehler's formula for complex `ρ` with `‖ρ‖ < 1`.
* `TauCeti.summable_norm_aeval_hermite_mul_aeval_hermite_mul_pow_div_factorial`:
  its absolute convergence.
* `TauCeti.hasSum_aeval_hermite_mul_aeval_hermite_mul_pow_div_factorial_of_abs_lt_one`,
  `TauCeti.summable_abs_aeval_hermite_mul_aeval_hermite_mul_pow_div_factorial`: the real forms.

## Proof outline

The Gaussian Fourier representation `TauCeti.integral_pow_mul_cexp_neg_sq_div_two_sub_I_mul`
writes `Heₙ(y)` as `iⁿ e^(y²/2) / √(2π)` times `∫ sⁿ e^(-s²/2 - i y s) ds`. Inserting it in the
series and summing under the integral with the exponential generating function
`Polynomial.hasSum_hermite_generating_function` at `t = i ρ s` leaves the Gaussian integral
`∫ exp (-(1 - ρ²) s² / 2 + i (ρ x - y) s) ds`, evaluated by `integral_cexp_quadratic`. The
termwise integration is justified by the bound
`∑ₙ |Heₙ(x)| |ρ s|ⁿ / n! < 2 e^(x²/2 + |ρ|² s²/2)` of
`TauCeti.tsum_norm_aeval_hermite_mul_pow_div_factorial_add_lt`, which is integrable against
`e^(-s²/2)` because `|ρ| < 1`.

## References

* F. G. Mehler, *Ueber die Entwicklung einer Function von beliebig vielen Variablen nach
  Laplaceschen Functionen höherer Ordnung*, J. Reine Angew. Math. 66 (1866), 161–176.
* *NIST Digital Library of Mathematical Functions*, [18.18.28](https://dlmf.nist.gov/18.18#E28),
  stated there for the physicists' polynomials `Hₙ(x) = 2^(n/2) Heₙ(x √2)`.
-/

public section

open Complex MeasureTheory Polynomial Filter
open scoped Nat Topology

namespace TauCeti

/-- The integrand obtained by inserting the Fourier representation of `Heₙ(y)` into the
`n`-th term of Mehler's series. -/
private noncomputable def mehlerIntegrand (x y : ℝ) (ρ : ℂ) (n : ℕ) (s : ℝ) : ℂ :=
  aeval (x : ℂ) (hermite n) * (I * ρ * s) ^ n / n ! *
    cexp (-(s : ℂ) ^ 2 / 2 - I * y * s)

private theorem continuous_mehlerIntegrand (x y : ℝ) (ρ : ℂ) (n : ℕ) :
    Continuous (mehlerIntegrand x y ρ n) := by
  unfold mehlerIntegrand
  fun_prop

private theorem norm_cexp_neg_sq_div_two_sub_I_mul (y s : ℝ) :
    ‖cexp (-(s : ℂ) ^ 2 / 2 - I * y * s)‖ = Real.exp (-(s ^ 2 / 2)) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im, pow_two, neg_div]

private theorem integrable_mehlerIntegrand (x y : ℝ) (ρ : ℂ) (n : ℕ) :
    Integrable (mehlerIntegrand x y ρ n) := by
  refine ((integrable_pow_mul_cexp_neg_sq_div_two_sub_I_mul n y).const_mul
    (aeval (x : ℂ) (hermite n) * (I * ρ) ^ n / n !)).congr (ae_of_all _ fun s ↦ ?_)
  simp only [mehlerIntegrand, mul_pow]
  ring

/-- The `n`-th term of Mehler's series, times `√(2π) e^(-y²/2)`, as an integral. -/
private theorem integral_mehlerIntegrand (x y : ℝ) (ρ : ℂ) (n : ℕ) :
    ∫ s, mehlerIntegrand x y ρ n s =
      aeval (x : ℂ) (hermite n) * aeval (y : ℂ) (hermite n) * ρ ^ n / n ! *
        ((Real.sqrt (2 * Real.pi) : ℂ) * cexp (-(y : ℂ) ^ 2 / 2)) := by
  have h : ∀ s : ℝ, mehlerIntegrand x y ρ n s =
      aeval (x : ℂ) (hermite n) * (I * ρ) ^ n / n ! *
        ((s : ℂ) ^ n * cexp (-(s : ℂ) ^ 2 / 2 - I * y * s)) := fun s ↦ by
    simp only [mehlerIntegrand, mul_pow]
    ring
  have hI : (I * ρ) ^ n * (-I) ^ n = ρ ^ n := by
    rw [← mul_pow, show I * ρ * -I = ρ by linear_combination (-ρ) * I_sq]
  simp_rw [h, integral_const_mul, integral_pow_mul_cexp_neg_sq_div_two_sub_I_mul]
  linear_combination (aeval (x : ℂ) (hermite n) / n ! * aeval (y : ℂ) (hermite n) *
    (Real.sqrt (2 * Real.pi) : ℂ) * cexp (-(y : ℂ) ^ 2 / 2)) * hI

private theorem summable_norm_mehlerIntegrand (x y : ℝ) (ρ : ℂ) (s : ℝ) :
    Summable fun n ↦ ‖mehlerIntegrand x y ρ n s‖ := by
  simp_rw [mehlerIntegrand, norm_mul (_ / _)]
  exact (summable_norm_aeval_hermite_mul_pow_div_factorial x (I * ρ * s)).mul_right _

private theorem hasSum_mehlerIntegrand (x y : ℝ) (ρ : ℂ) (s : ℝ) :
    HasSum (fun n ↦ mehlerIntegrand x y ρ n s)
      (cexp ((-(1 - ρ ^ 2) / 2) * (s : ℂ) ^ 2 + I * (ρ * x - y) * s + 0)) := by
  convert (hasSum_hermite_generating_function x (I * ρ * s)).mul_right
    (cexp (-(s : ℂ) ^ 2 / 2 - I * y * s)) using 1
  · simp only [mehlerIntegrand]
  rw [← Complex.exp_add]
  congr 1
  linear_combination (ρ ^ 2 * (s : ℂ) ^ 2 / 2) * I_sq

/-- The Gaussian majorant of the series of norms of the Mehler integrands. -/
private theorem tsum_norm_mehlerIntegrand_le (x y : ℝ) (ρ : ℂ) (s : ℝ) :
    ∑' n, ‖mehlerIntegrand x y ρ n s‖ ≤
      2 * Real.exp (x ^ 2 / 2) * Real.exp (-((1 - ‖ρ‖ ^ 2) / 2) * s ^ 2) := by
  have hlt := tsum_norm_aeval_hermite_mul_pow_div_factorial_add_lt x (I * ρ * s) 0
  simp only [add_zero] at hlt
  simp_rw [mehlerIntegrand, norm_mul (_ / _), tsum_mul_right, norm_cexp_neg_sq_div_two_sub_I_mul]
  calc (∑' n, ‖aeval (x : ℂ) (hermite n) * (I * ρ * s) ^ n / (n ! : ℂ)‖) * Real.exp (-(s ^ 2 / 2))
      ≤ 2 * Real.exp (x ^ 2 / 2 + ‖I * ρ * s‖ ^ 2 / 2) * Real.exp (-(s ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_right hlt.le (Real.exp_pos _).le
    _ = 2 * Real.exp (x ^ 2 / 2) * Real.exp (-((1 - ‖ρ‖ ^ 2) / 2) * s ^ 2) := by
        have hn : ‖I * ρ * s‖ ^ 2 = ‖ρ‖ ^ 2 * s ^ 2 := by
          rw [norm_mul, norm_mul, norm_I, Complex.norm_real, Real.norm_eq_abs, one_mul, mul_pow,
            sq_abs]
        rw [hn]
        simp only [mul_assoc, ← Real.exp_add]
        congr 2
        ring

/-- The series of norms of the Mehler integrands has an integrable sum when `‖ρ‖ < 1`. -/
private theorem integrable_tsum_norm_mehlerIntegrand (x y : ℝ) {ρ : ℂ} (hρ : ‖ρ‖ < 1) :
    Integrable fun s ↦ ∑' n, ‖mehlerIntegrand x y ρ n s‖ := by
  have hb : 0 < (1 - ‖ρ‖ ^ 2) / 2 := by
    have : ‖ρ‖ ^ 2 < 1 := by nlinarith [norm_nonneg ρ]
    linarith
  have hmeas : Measurable fun s ↦ ∑' n, ‖mehlerIntegrand x y ρ n s‖ :=
    measurable_of_tendsto_metrizable
      (f := fun N s ↦ ∑ n ∈ Finset.range N, ‖mehlerIntegrand x y ρ n s‖)
      (fun _ ↦ Finset.measurable_sum _ fun n _ ↦
        (continuous_mehlerIntegrand x y ρ n).norm.measurable)
      (tendsto_pi_nhds.2 fun s ↦ (summable_norm_mehlerIntegrand x y ρ s).hasSum.tendsto_sum_nat)
  refine ((integrable_exp_neg_mul_sq hb).const_mul (2 * Real.exp (x ^ 2 / 2))).mono'
    hmeas.aestronglyMeasurable (ae_of_all _ fun s ↦ ?_)
  rw [Real.norm_of_nonneg (tsum_nonneg fun n ↦ norm_nonneg _)]
  exact tsum_norm_mehlerIntegrand_le x y ρ s

/-- The integrals of the norms of the Mehler integrands are summable when `‖ρ‖ < 1`. -/
private theorem summable_integral_norm_mehlerIntegrand (x y : ℝ) {ρ : ℂ} (hρ : ‖ρ‖ < 1) :
    Summable fun n ↦ ∫ s, ‖mehlerIntegrand x y ρ n s‖ :=
  (hasSum_integral_of_dominated_convergence (fun n s ↦ ‖mehlerIntegrand x y ρ n s‖)
    (fun n ↦ (continuous_mehlerIntegrand x y ρ n).norm.aestronglyMeasurable)
    (fun _ ↦ ae_of_all _ fun _ ↦ (norm_norm _).le)
    (ae_of_all _ (summable_norm_mehlerIntegrand x y ρ))
    (integrable_tsum_norm_mehlerIntegrand x y hρ)
    (ae_of_all _ fun s ↦ (summable_norm_mehlerIntegrand x y ρ s).hasSum)).summable

/-- The nonzero constant `√(2π) e^(-y²/2)` relating the terms of Mehler's series to the
integrals of the Mehler integrands. -/
private theorem sqrt_two_pi_mul_cexp_ne_zero (y : ℝ) :
    (Real.sqrt (2 * Real.pi) : ℂ) * cexp (-(y : ℂ) ^ 2 / 2) ≠ 0 :=
  mul_ne_zero (ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne') (Complex.exp_ne_zero _)

/-- **Absolute convergence of Mehler's series.** For real `x`, `y` and complex `ρ` with
`‖ρ‖ < 1`, the series `∑ₙ Heₙ(x) Heₙ(y) ρⁿ / n!` converges absolutely. -/
theorem summable_norm_aeval_hermite_mul_aeval_hermite_mul_pow_div_factorial (x y : ℝ) {ρ : ℂ}
    (hρ : ‖ρ‖ < 1) :
    Summable fun n : ℕ ↦
      ‖aeval (x : ℂ) (hermite n) * aeval (y : ℂ) (hermite n) * ρ ^ n / (n ! : ℂ)‖ := by
  set c : ℂ := (Real.sqrt (2 * Real.pi) : ℂ) * cexp (-(y : ℂ) ^ 2 / 2)
  have hc : 0 < ‖c‖ := norm_pos_iff.2 (sqrt_two_pi_mul_cexp_ne_zero y)
  refine Summable.of_nonneg_of_le (fun n ↦ norm_nonneg _) (fun n ↦ ?_)
    ((summable_integral_norm_mehlerIntegrand x y hρ).div_const ‖c‖)
  rw [le_div_iff₀ hc, ← norm_mul, ← integral_mehlerIntegrand]
  exact norm_integral_le_integral_norm _

/-- **Mehler's formula.** For real `x`, `y` and complex `ρ` with `‖ρ‖ < 1`,
`∑ₙ Heₙ(x) Heₙ(y) ρⁿ / n! = (1 - ρ²)^(-1/2) exp (-(ρ² x² - 2 ρ x y + ρ² y²) / (2 (1 - ρ²)))`,
with the principal branch of the power. -/
theorem hasSum_aeval_hermite_mul_aeval_hermite_mul_pow_div_factorial_of_norm_lt_one (x y : ℝ)
    {ρ : ℂ} (hρ : ‖ρ‖ < 1) :
    HasSum (fun n : ℕ ↦ aeval (x : ℂ) (hermite n) * aeval (y : ℂ) (hermite n) * ρ ^ n / n !)
      ((1 - ρ ^ 2) ^ (-(1 / 2 : ℂ)) *
        cexp (-(ρ ^ 2 * x ^ 2 - 2 * ρ * x * y + ρ ^ 2 * y ^ 2) / (2 * (1 - ρ ^ 2)))) := by
  have hre : 0 < (1 - ρ ^ 2).re := by
    have h1 : (ρ ^ 2).re ≤ ‖ρ‖ ^ 2 := by rw [← norm_pow]; exact re_le_norm _
    have h2 : ‖ρ‖ ^ 2 < 1 := by nlinarith [norm_nonneg ρ]
    rw [sub_re, one_re]
    linarith
  have hne : 1 - ρ ^ 2 ≠ 0 := fun h ↦ by simp [h] at hre
  have hb : (-(1 - ρ ^ 2) / 2).re < 0 := by
    rw [div_ofNat_re, neg_re]
    linarith
  have hsum := hasSum_integral_of_summable_integral_norm (integrable_mehlerIntegrand x y ρ)
    (summable_integral_norm_mehlerIntegrand x y hρ)
  simp_rw [integral_mehlerIntegrand, fun s ↦ (hasSum_mehlerIntegrand x y ρ s).tsum_eq,
    integral_cexp_quadratic hb] at hsum
  convert hsum.div_const ((Real.sqrt (2 * Real.pi) : ℂ) * cexp (-(y : ℂ) ^ 2 / 2)) using 1
  · ext n
    rw [mul_div_cancel_right₀ _ (sqrt_two_pi_mul_cexp_ne_zero y)]
  -- The constant: `(2π / (1 - ρ²))^(1/2) = √(2π) (1 - ρ²)^(-1/2)`.
  have harg : (1 - ρ ^ 2).arg ≠ Real.pi := fun h ↦ by
    have := (arg_eq_pi_iff.1 h).1
    linarith
  have hconst : ((Real.pi : ℂ) / -(-(1 - ρ ^ 2) / 2)) ^ (1 / 2 : ℂ) =
      (Real.sqrt (2 * Real.pi) : ℂ) * (1 - ρ ^ 2) ^ (-(1 / 2 : ℂ)) := by
    rw [show (Real.pi : ℂ) / -(-(1 - ρ ^ 2) / 2) = ((2 * Real.pi : ℝ) : ℂ) * (1 - ρ ^ 2)⁻¹ by
        push_cast; field_simp, ofReal_mul_cpow (by positivity), inv_cpow _ _ harg, cpow_neg,
      Real.sqrt_eq_rpow, ofReal_cpow (by positivity)]
    push_cast
    ring_nf
  have hexp : cexp (0 - (I * (ρ * x - y)) ^ 2 / (4 * (-(1 - ρ ^ 2) / 2))) =
      cexp (-(ρ ^ 2 * x ^ 2 - 2 * ρ * x * y + ρ ^ 2 * y ^ 2) / (2 * (1 - ρ ^ 2))) *
        cexp (-(y : ℂ) ^ 2 / 2) := by
    rw [← Complex.exp_add]
    congr 1
    field_simp
    linear_combination 4 * (ρ * x - y) ^ 2 * I_sq
  have hsqrt : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'
  rw [hconst, hexp]
  field_simp

private theorem ofReal_aeval_hermite (z : ℝ) (n : ℕ) :
    ((aeval z (hermite n) : ℝ) : ℂ) = aeval (z : ℂ) (hermite n) :=
  (aeval_algebraMap_apply ℂ z (hermite n)).symm

/-- **Absolute convergence of Mehler's series, real form.** For real `x`, `y` and `|ρ| < 1`,
`∑ₙ |Heₙ(x) Heₙ(y) ρⁿ / n!|` converges. -/
theorem summable_abs_aeval_hermite_mul_aeval_hermite_mul_pow_div_factorial (x y : ℝ) {ρ : ℝ}
    (hρ : |ρ| < 1) :
    Summable fun n : ℕ ↦ |aeval x (hermite n) * aeval y (hermite n) * ρ ^ n / n !| := by
  refine (summable_norm_aeval_hermite_mul_aeval_hermite_mul_pow_div_factorial x y
    (ρ := ρ) (by rwa [Complex.norm_real, Real.norm_eq_abs])).congr fun n ↦ ?_
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  push_cast
  rw [ofReal_aeval_hermite, ofReal_aeval_hermite]

/-- **Mehler's formula, real form.** For real `x`, `y` and `|ρ| < 1`,
`∑ₙ Heₙ(x) Heₙ(y) ρⁿ / n! = (1 - ρ²)^(-1/2) exp (-(ρ² x² - 2 ρ x y + ρ² y²) / (2 (1 - ρ²)))`. -/
theorem hasSum_aeval_hermite_mul_aeval_hermite_mul_pow_div_factorial_of_abs_lt_one (x y : ℝ)
    {ρ : ℝ} (hρ : |ρ| < 1) :
    HasSum (fun n : ℕ ↦ aeval x (hermite n) * aeval y (hermite n) * ρ ^ n / n !)
      ((1 - ρ ^ 2) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-(ρ ^ 2 * x ^ 2 - 2 * ρ * x * y + ρ ^ 2 * y ^ 2) / (2 * (1 - ρ ^ 2)))) := by
  have h1 : 0 ≤ 1 - ρ ^ 2 := by nlinarith [abs_nonneg ρ, sq_abs ρ]
  refine Complex.hasSum_ofReal.1 ?_
  convert hasSum_aeval_hermite_mul_aeval_hermite_mul_pow_div_factorial_of_norm_lt_one x y
    (ρ := ρ) (by rwa [Complex.norm_real, Real.norm_eq_abs]) using 1
  · ext n
    push_cast
    rw [ofReal_aeval_hermite, ofReal_aeval_hermite]
  · rw [Complex.ofReal_mul, Complex.ofReal_cpow h1, Complex.ofReal_exp]
    norm_num

end TauCeti
