/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Complex powers as Gamma mixtures of exponentials

For a complex exponent `α` with `-1 < Re α` and `0 < x`, Euler's integral gives
`x ^ (-(α + 1)) = Γ(α + 1)⁻¹ * ∫ s in Ioi 0, s ^ α * exp (-(x * s))`, with principal powers of
positive real bases. Substituting this into a power-weighted half-line integral and exchanging
the two integrals turns it into a power-weighted integral of the Laplace transform of the
integrand:

`∫ x in Ioi 0, x ^ (-(α + 1)) • g x =
  Γ(α + 1)⁻¹ • ∫ s in Ioi 0, s ^ α • ∫ x in Ioi 0, exp (-(x * s)) • g x`.

The only hypothesis is integrability of the left-hand integrand, which by Tonelli's theorem is
exactly the absolute integrability needed for Fubini's theorem, since
`‖x ^ (-(α + 1))‖ = x ^ (-(Re α + 1))`. The real-exponent case is
`TauCeti.integral_Ioi_rpow_neg_smul`.

## Main results

* `Complex.integral_Ioi_cpow_mul_exp_neg_mul`: Euler's integral
  `∫ s in Ioi 0, s ^ α * exp (-(x * s)) = x ^ (-(α + 1)) * Γ(α + 1)`.
* `Complex.integrable_cpow_mul_exp_neg_mul_smul_prod`: the joint integrand of the Gamma-mixture
  representation is integrable on the product of two half-lines.
* `Complex.integral_Ioi_cpow_neg_smul`: the exchange identity displayed above.
-/

public section

noncomputable section

open MeasureTheory Set

namespace Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {α : ℂ} {g : ℝ → E}

/-- **Euler's integral with a complex exponent**: for `-1 < Re α` and `0 ≤ x`,
`∫ s in Ioi 0, s ^ α * exp (-(x * s)) = x ^ (-(α + 1)) * Γ(α + 1)`. At `x = 0` both sides are `0`:
the integral diverges, and `0 ^ (-(α + 1)) = 0`. -/
theorem integral_Ioi_cpow_mul_exp_neg_mul (hα : -1 < α.re) {x : ℝ} (hx : 0 ≤ x) :
    ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ α * (Real.exp (-(x * s)) : ℂ) =
      (x : ℂ) ^ (-(α + 1)) * Gamma (α + 1) := by
  rcases hx.eq_or_lt with rfl | hx
  · have hne : -(α + 1) ≠ 0 := fun h ↦ by
      have := congrArg re h
      simp only [neg_re, add_re, one_re, zero_re] at this
      linarith
    rw [ofReal_zero, zero_cpow hne, zero_mul]
    simp [setIntegral_Ioi_zero_cpow]
  have h := integral_cpow_mul_exp_neg_mul_Ioi (a := α + 1) (by simp; linarith) hx
  simp only [add_sub_cancel_right] at h
  rw [one_div, inv_cpow _ _ (by rw [arg_ofReal_of_nonneg hx.le]; exact Real.pi_ne_zero.symm),
    ← cpow_neg] at h
  push_cast
  exact h

/-- The joint integrand `(x, s) ↦ s ^ α exp (-x s) • g x` of the Gamma-mixture representation is
integrable on the product of two positive half-lines whenever `x ↦ x ^ (-(α + 1)) • g x` is
integrable on the positive half-line. -/
theorem integrable_cpow_mul_exp_neg_mul_smul_prod (hα : -1 < α.re)
    (hint : IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (-(α + 1)) • g x) (Ioi 0)) :
    Integrable (Function.uncurry fun x s : ℝ ↦ ((s : ℂ) ^ α * (Real.exp (-(x * s)) : ℂ)) • g x)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  have hΓ : Gamma (α + 1) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hsint (x : ℝ) (hx : 0 < x) :
      IntegrableOn (fun s : ℝ ↦ (s : ℂ) ^ α * (Real.exp (-(x * s)) : ℂ)) (Ioi 0) := by
    refine Integrable.of_integral_ne_zero ?_
    rw [integral_Ioi_cpow_mul_exp_neg_mul hα hx.le]
    exact mul_ne_zero (cpow_ne_zero_iff.2 (Or.inl (ofReal_ne_zero.2 hx.ne'))) hΓ
  -- `g` is recovered from the integrand by multiplying back the nonvanishing power.
  have hg : AEStronglyMeasurable g (volume.restrict (Ioi 0)) := by
    refine ((Measurable.aestronglyMeasurable (by fun_prop : Measurable fun x : ℝ ↦
      (x : ℂ) ^ (α + 1))).smul hint.aestronglyMeasurable).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    rw [Pi.smul_apply', smul_smul, ← cpow_add _ _ (ofReal_ne_zero.2 hx.ne'), add_neg_cancel,
      cpow_zero, one_smul]
  have hmeas : AEStronglyMeasurable (Function.uncurry fun x s : ℝ ↦
      ((s : ℂ) ^ α * (Real.exp (-(x * s)) : ℂ)) • g x)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) :=
    (Measurable.aestronglyMeasurable (by fun_prop)).smul hg.comp_fst
  rw [integrable_prod_iff hmeas]
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    exact (hsint x hx).smul_const (g x)
  · refine (hint.norm.const_mul (Real.Gamma (α.re + 1))).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    have hE := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := α.re + 1) (by linarith) hx
    rw [add_sub_cancel_right] at hE
    simp only [Function.uncurry_apply_pair, norm_smul]
    rw [integral_mul_const, setIntegral_congr_fun measurableSet_Ioi (fun s (hs : 0 < s) ↦ by
        rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hs, norm_real, Real.norm_of_nonneg
          (Real.exp_pos _).le]),
      hE, norm_cpow_eq_rpow_re_of_pos hx, one_div, Real.inv_rpow hx.le,
      ← Real.rpow_neg hx.le]
    simp only [neg_re, add_re, one_re]
    ring

/-- **Complex powers as Gamma mixtures of exponentials.** For `-1 < Re α`, a power-weighted
half-line integral is a power-weighted integral of Laplace transforms:
`∫ x in Ioi 0, x ^ (-(α + 1)) • g x =
  Γ(α + 1)⁻¹ • ∫ s in Ioi 0, s ^ α • ∫ x in Ioi 0, exp (-(x * s)) • g x`. -/
theorem integral_Ioi_cpow_neg_smul (hα : -1 < α.re)
    (hint : IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (-(α + 1)) • g x) (Ioi 0)) :
    ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (-(α + 1)) • g x =
      (Gamma (α + 1))⁻¹ •
        ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ α • ∫ x in Ioi (0 : ℝ), Real.exp (-(x * s)) • g x := by
  by_cases hE : CompleteSpace E
  swap
  · simp [integral_of_not_completeSpace hE]
  have hΓ : Gamma (α + 1) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  calc
    _ = ∫ x in Ioi (0 : ℝ), (Gamma (α + 1))⁻¹ •
          ∫ s in Ioi (0 : ℝ), ((s : ℂ) ^ α * (Real.exp (-(x * s)) : ℂ)) • g x := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
      rw [integral_smul_const, integral_Ioi_cpow_mul_exp_neg_mul hα hx.le, smul_smul,
        mul_left_comm, inv_mul_cancel₀ hΓ, mul_one]
    _ = (Gamma (α + 1))⁻¹ • ∫ s in Ioi (0 : ℝ), ∫ x in Ioi (0 : ℝ),
          ((s : ℂ) ^ α * (Real.exp (-(x * s)) : ℂ)) • g x := by
      rw [integral_smul, integral_integral_swap
        (integrable_cpow_mul_exp_neg_mul_smul_prod hα hint)]
    _ = _ := by
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
      simp only [mul_smul, coe_smul, integral_smul]

end Complex
