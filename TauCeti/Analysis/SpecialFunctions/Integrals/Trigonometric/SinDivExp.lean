/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.LaplaceTransform.Exponential
import TauCeti.Analysis.SpecialFunctions.Exp.InvSubOne
import TauCeti.Analysis.SpecialFunctions.Integrals.BoseEinstein
import TauCeti.Analysis.SpecialFunctions.Trigonometric.PartialFraction

/-!
# Legendre's sine integral

For `c > 0` and real `t ≠ 0`,

`∫₀^∞ sin (t s) / (e^{cs} - 1) ds = (π / c) (1 / (e^{2πt/c} - 1) + 1/2) - 1 / (2t)`,

in particular `∫₀^∞ sin (t s) / (e^{2πs} - 1) ds = (1 / (e^t - 1) - 1/t + 1/2) / 2`. Expanding
`1 / (e^{cs} - 1)` in powers of `e^{-cs}` and integrating term by term gives the series
`∑_{n ≥ 1} t / (t² + (cn)²)`, which is the partial-fraction expansion of `1 / (e^u - 1)` at
`u = 2πt / c`.

## Main results

* `Real.integrableOn_sin_mul_div_exp_mul_sub_one`: absolute convergence.
* `Real.hasSum_integral_sin_mul_div_exp_mul_sub_one`: the integral as a series.
* `Real.integral_Ioi_sin_mul_div_exp_mul_sub_one`,
  `Real.integral_Ioi_sin_mul_div_exp_two_pi_mul_sub_one`: the values.

## References

* T. J. I’A. Bromwich, *An Introduction to the Theory of Infinite Series*, Macmillan, 1908,
  §176, Example 1 (termwise integration for Legendre’s sine integral).
* E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, 4th ed., Cambridge University
  Press, 1927, §7.2.
-/

public section

open MeasureTheory Set

namespace Real

/-- `|sin (t s)| / (e^{cs} - 1) ≤ |t| s / (e^{cs} - 1)` makes the integrand of Legendre's sine
integral integrable on `(0, ∞)`, for `c > 0` and every real `t`. -/
theorem integrableOn_sin_mul_div_exp_mul_sub_one {c : ℝ} (hc : 0 < c) (t : ℝ) :
    IntegrableOn (fun s : ℝ ↦ sin (t * s) / (exp (c * s) - 1)) (Ioi 0) := by
  refine ((TauCeti.integrableOn_pow_div_exp_mul_sub_one le_rfl hc).const_mul |t|).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
  have he : 0 < exp (c * s) - 1 := sub_pos.2 (one_lt_exp_iff.2 (by positivity))
  rw [norm_div, norm_of_nonneg he.le, norm_eq_abs, pow_one, ← mul_div_assoc]
  gcongr
  simpa [abs_mul, abs_of_pos hs] using abs_sin_le_abs (x := t * s)

/-- The series form of Legendre's sine integral: for `c > 0` and every real `t`,
`∫₀^∞ sin (t s) / (e^{cs} - 1) ds = ∑_{n ≥ 1} t / (t² + (cn)²)`. -/
theorem hasSum_integral_sin_mul_div_exp_mul_sub_one {c : ℝ} (hc₀ : 0 < c) (t : ℝ) :
    HasSum (fun n : ℕ ↦ t / (t ^ 2 + (c * (n + 1)) ^ 2))
      (∫ s in Ioi (0 : ℝ), sin (t * s) / (exp (c * s) - 1)) := by
  have hc (n : ℕ) : 0 < c * ((n : ℝ) + 1) := by positivity
  let F : ℕ → ℝ → ℝ := fun n s ↦ exp (-(c * (n + 1) * s)) * sin (t * s)
  have hFc (n : ℕ) (s : ℝ) : ((F n s : ℝ) : ℂ) =
      Complex.exp (-((c * (n + 1) : ℝ) * s)) * Complex.sin ((t : ℂ) * s) := by
    simp [F]
  have hval (n : ℕ) : ∫ s in Ioi (0 : ℝ), F n s = t / (t ^ 2 + (c * (n + 1)) ^ 2) := by
    have h := (TauCeti.hasLaplace_sin (s := (c * (n + 1) : ℝ)) (a := t)
      (by simpa only [Complex.ofReal_im, Complex.ofReal_re, abs_zero] using hc n)).integral_eq
    simp only [smul_eq_mul, neg_mul, ← hFc, integral_complex_ofReal] at h
    rw [add_comm (t ^ 2)]
    exact_mod_cast h
  have hgeom (s : ℝ) (hs : 0 < s) (a : ℝ) :
      HasSum (fun n : ℕ ↦ a * exp (-(c * (n + 1) * s))) (a / (exp (c * s) - 1)) := by
    refine (hasSum_mul_exp_neg_nat_succ_mul a (by positivity : 0 < c * s)).congr_fun fun n ↦ ?_
    ring_nf
  have hsum : HasSum (fun n ↦ ∫ s in Ioi (0 : ℝ), F n s)
      (∫ s in Ioi (0 : ℝ), sin (t * s) / (exp (c * s) - 1)) := by
    refine hasSum_integral_of_dominated_convergence (F := F)
      (fun n s ↦ |t| * s * exp (-(c * (n + 1) * s)))
      (fun n ↦ by unfold F; fun_prop) ?_ ?_ ?_ ?_
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
      unfold F
      rw [norm_mul, norm_of_nonneg (exp_pos _).le, norm_eq_abs, mul_comm]
      gcongr
      simpa [abs_mul, abs_of_pos hs] using abs_sin_le_abs (x := t * s)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact (hgeom s hs _).summable
    · refine ((TauCeti.integrableOn_pow_div_exp_mul_sub_one le_rfl hc₀).const_mul |t|).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      rw [pow_one, ← mul_div_assoc, (hgeom s hs _).tsum_eq]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact (hgeom s hs (sin (t * s))).congr_fun fun n ↦ mul_comm _ _
  simpa only [hval] using hsum

/-- **Legendre's sine integral**: for `c > 0` and real `t ≠ 0`,
`∫₀^∞ sin (t s) / (e^{cs} - 1) ds = (π / c) (1 / (e^{2πt/c} - 1) + 1/2) - 1 / (2t)`. -/
theorem integral_Ioi_sin_mul_div_exp_mul_sub_one {c t : ℝ} (hc : 0 < c) (ht : t ≠ 0) :
    ∫ s in Ioi (0 : ℝ), sin (t * s) / (exp (c * s) - 1) =
      π / c * (1 / (exp (2 * π * t / c) - 1) + 1 / 2) - 1 / (2 * t) := by
  have hu : 2 * π * t / c ≠ 0 := by positivity
  refine (hasSum_integral_sin_mul_div_exp_mul_sub_one hc t).unique ?_
  convert (TauCeti.hasSum_two_mul_div_sq_add_two_pi_mul_sq_real hu).mul_left (π / c) using 1
  · funext n
    have h₁ : (2 * π * t / c) ^ 2 + (2 * π * (n + 1)) ^ 2 =
        (2 * π / c) ^ 2 * (t ^ 2 + (c * (n + 1)) ^ 2) := by
      field_simp
    rw [h₁]
    field_simp
  · field_simp
    ring

/-- Legendre's sine integral at `c = 2π`: for real `t ≠ 0`,
`∫₀^∞ sin (t s) / (e^{2πs} - 1) ds = (1 / (e^t - 1) - 1/t + 1/2) / 2`. -/
theorem integral_Ioi_sin_mul_div_exp_two_pi_mul_sub_one {t : ℝ} (ht : t ≠ 0) :
    ∫ s in Ioi (0 : ℝ), sin (t * s) / (exp (2 * π * s) - 1) =
      1 / 2 * (1 / (exp t - 1) - 1 / t + 1 / 2) := by
  rw [integral_Ioi_sin_mul_div_exp_mul_sub_one two_pi_pos ht, mul_div_cancel_left₀ t two_pi_pos.ne']
  field_simp
  ring

end Real
