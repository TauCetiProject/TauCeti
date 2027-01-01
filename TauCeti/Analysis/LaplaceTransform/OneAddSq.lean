/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Analysis.SpecialFunctions.Arsinh
import TauCeti.Analysis.Complex.ParametricIntegralHolomorphy
import TauCeti.Analysis.SpecialFunctions.Pow.Exp.Shift
import TauCeti.MeasureTheory.Integral.Exp.Complex

/-!
# Laplace integral of a complex power of `1 + t²`

On the right half-plane the exponential dominates every real power of the quadratic,
so the Laplace integral is entire in the exponent. At exponent `−1/2`, the substitution `t = sinh u`
cancels the power against the Jacobian.
-/

public section

open Filter MeasureTheory Set

namespace Complex

/-- The integral of DLMF 11.5.2 converges absolutely for every exponent, and is an entire function
of the exponent. -/
private theorem integrableOn_and_differentiable_integral {z : ℂ} (hz : 0 < z.re) :
    (∀ s : ℂ, IntegrableOn (fun t : ℝ => exp (-z * t) * (1 + (t : ℂ) ^ 2) ^ s) (Ioi 0)) ∧
      Differentiable ℂ fun s : ℂ =>
        ∫ t in Ioi (0 : ℝ), exp (-z * t) * (1 + (t : ℂ) ^ 2) ^ s := by
  have key (σ : ℝ) : Integrable (fun t : ℝ => exp (-z * t) * ((1 + t ^ 2) ^ σ : ℝ))
      (volume.restrict (Ioi 0)) := by
    have hcont : Continuous fun t : ℝ => ((1 + t ^ 2) ^ σ : ℝ) :=
      (by fun_prop : Continuous fun t : ℝ => 1 + t ^ 2).rpow_const fun t => .inl (by positivity)
    refine TauCeti.integrable_cexp_neg_mul_smul_of_norm_le_mul_exp
      (f := fun t : ℝ => (((1 + t ^ 2) ^ σ : ℝ) : ℂ))
      (M := (2 * |σ| / (z.re / 2)) ^ (2 * |σ|) * Real.exp (2 * (z.re / 2)))
      (continuous_ofReal.comp hcont).aestronglyMeasurable ?_ (half_lt_self hz)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht : 0 ≤ t := (mem_Ioi.1 ht).le
    have hpow : (1 + t ^ 2) ^ σ ≤ (t + 2) ^ (2 * |σ|) := by
      calc (1 + t ^ 2) ^ σ ≤ (1 + t ^ 2) ^ |σ| :=
            Real.rpow_le_rpow_of_exponent_le (by nlinarith) (le_abs_self σ)
        _ ≤ ((t + 2) ^ (2 : ℝ)) ^ |σ| := by
            gcongr
            rw [Real.rpow_two]
            nlinarith
        _ = (t + 2) ^ (2 * |σ|) := (Real.rpow_mul (by positivity) _ _).symm
    rw [norm_real, Real.norm_of_nonneg (by positivity)]
    exact hpow.trans (Real.add_rpow_le_mul_exp (by positivity) (half_pos hz) (by positivity))
  have h := TauCeti.integrable_and_differentiable_integral_mul_cpow (fun t : ℝ => by positivity)
    (Frequently.of_forall key) (Frequently.of_forall key)
  simp only [ofReal_add, ofReal_one, ofReal_pow] at h
  exact h

/-- For `re z > 0` the integral `∫₀^∞ e^{−zt} (1 + t²)^s dt` converges absolutely for every
exponent `s`; at `s = ν − 1/2` it is the integral of DLMF 11.5.2. -/
theorem integrableOn_exp_neg_mul_mul_one_add_sq_cpow (s : ℂ) {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ => exp (-z * t) * (1 + (t : ℂ) ^ 2) ^ s) (Ioi 0) :=
  (integrableOn_and_differentiable_integral hz).1 _

/-- For `Re z > 0`, the Laplace integral of `(1 + t²)^s` is entire in `s`. -/
theorem differentiable_integral_exp_neg_mul_mul_one_add_sq_cpow {z : ℂ} (hz : 0 < z.re) :
    Differentiable ℂ fun s : ℂ =>
      ∫ t in Ioi (0 : ℝ), exp (-z * t) * (1 + (t : ℂ) ^ 2) ^ s :=
  (integrableOn_and_differentiable_integral hz).2

/-- The substitution `t = sinh u` in the integrand of DLMF 11.5.2 at `ν = 0`. -/
private theorem cosh_smul_exp_neg_mul_sinh (z : ℂ) (u : ℝ) :
    Real.cosh u • (exp (-z * (Real.sinh u : ℝ)) * (1 + ((Real.sinh u : ℝ) : ℂ) ^ 2) ^
      (-(1 / 2 : ℂ))) = exp (-z * Real.sinh u) := by
  have hbase : (1 + ((Real.sinh u : ℝ) : ℂ) ^ 2) ^ (-(1 / 2 : ℂ)) =
      ((Real.cosh u : ℝ) : ℂ)⁻¹ := by
    have hs : 1 + (Real.sinh u : ℂ) ^ 2 = (Real.cosh u : ℂ) ^ 2 := by
      exact_mod_cast (Real.cosh_sq' u).symm
    rw [hs, one_div, cpow_neg, sq_cpow_two_inv (by simpa using Real.cosh_pos u)]
  rw [hbase, real_smul, mul_left_comm, mul_inv_cancel₀
    (ofReal_ne_zero.2 (Real.cosh_pos u).ne'), mul_one]

/-- The integral of DLMF 11.5.3 converges absolutely for `re z > 0`. -/
theorem integrableOn_exp_neg_mul_sinh {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun u : ℝ => exp (-z * Real.sinh u)) (Ioi 0) := by
  have h := (integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn measurableSet_Ioi
    (fun u _ => (Real.hasDerivAt_sinh u).hasDerivWithinAt) (Real.sinh_strictMono.monotone.monotoneOn
      _) (fun t : ℝ => exp (-z * t) * (1 + (t : ℂ) ^ 2) ^ (-(1 / 2 : ℂ)))).1
    (Real.image_sinh_Ioi_zero ▸ integrableOn_exp_neg_mul_mul_one_add_sq_cpow _ hz)
  simpa only [cosh_smul_exp_neg_mul_sinh] using h

/-- Substituting `t = sinh u` removes the inverse square root from the Laplace integral. -/
theorem integral_exp_neg_mul_mul_one_add_sq_cpow_eq_integral_exp_neg_mul_sinh (z : ℂ) :
    (∫ t in Ioi (0 : ℝ), exp (-z * t) * (1 + (t : ℂ) ^ 2) ^ (-(1 / 2 : ℂ))) =
      ∫ u in Ioi (0 : ℝ), exp (-z * Real.sinh u) := by
  have h := integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioi
    (fun u _ => (Real.hasDerivAt_sinh u).hasDerivWithinAt) (Real.sinh_strictMono.monotone.monotoneOn
      (Ioi 0)) fun t : ℝ => exp (-z * t) * (1 + (t : ℂ) ^ 2) ^ (-(1 / 2 : ℂ))
  simpa only [cosh_smul_exp_neg_mul_sinh, Real.image_sinh_Ioi_zero] using h

end Complex
