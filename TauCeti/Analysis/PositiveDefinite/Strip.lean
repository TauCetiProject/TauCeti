/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PositiveDefinite.Cosh
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.Fourier.BilateralLaplace
import TauCeti.Analysis.Bochner.Fourier.Criterion

/-!
# Odlyzko's positivity criterion on the critical strip

For a continuous complex-valued positive definite function `f`, dividing by `cosh (x / 2)`
gives a test function whose transform with kernel `exp ((s - 1/2) x)` has nonnegative real
part throughout `0 ≤ Re(s) ≤ 1`. This permits dropping every zero contribution in a lower
bound for the log discriminant, even for zeros away from the central line.

For integrable `f`, `MeasureTheory.Integrable.div_cosh_mul_exp` in
`TauCeti.MeasureTheory.Integral.Cosh` ensures convergence on the closed strip. The sign
assertion also holds when only the weighted integrand is integrable,
and the integral is zero by convention when that integrand is not integrable.

We use the Fourier positivity theorem `TauCeti.fourier_nonneg_of_isPositiveDefiniteSub`
after multiplying by the positive definite hyperbolic cosine quotient. Positive definiteness
supplies conjugate symmetry, which reduces to evenness for real data.
Nonnegativity of the test function itself is a separate condition used for the prime terms.

See A. M. Odlyzko, *Bounds for discriminants and related estimates for class numbers,
regulators and zeros of zeta functions*, §2, after (2.3), p. 122.
-/

public section

open MeasureTheory Real
open scoped ComplexConjugate ComplexOrder

namespace TauCeti.IsPositiveDefiniteSub

variable {f : ℝ → ℂ}

/-- Dividing a continuous complex-valued positive definite function by `cosh (b x)`
gives a bilateral exponential transform with nonnegative real part on `|Re(z)| ≤ |b|`. -/
theorem re_integral_div_cosh_mul_exp_nonneg
    (hp : IsPositiveDefiniteSub f) (hc : Continuous f)
    {b : ℝ} {z : ℂ} (hz : |z.re| ≤ |b|) :
    0 ≤ (∫ x : ℝ, f x / (cosh (b * x) : ℂ) * Complex.exp (z * x)).re := by
  by_cases hi : Integrable (fun x : ℝ ↦ f x / (cosh (b * x) : ℂ) * Complex.exp (z * x))
  case neg => rw [integral_undef hi, Complex.zero_re]
  have hsymm (x : ℝ) : f (-x) / (cosh (b * -x) : ℂ) = conj (f x / (cosh (b * x) : ℂ)) := by
    rw [hp.map_neg, mul_neg, cosh_neg, map_div₀, Complex.conj_ofReal]
  rw [← Complex.zero_le_real, re_integral_mul_exp_eq_fourier_mul_cosh hsymm hi]
  refine fourier_nonneg_of_isPositiveDefiniteSub ?_ ?_ _
  · exact (hc.div (by fun_prop) (fun _ ↦ Complex.ofReal_ne_zero.mpr
      (cosh_pos _).ne')).mul (by fun_prop)
  · simpa only [div_mul_eq_mul_div, mul_div_assoc, Complex.ofReal_div] using
      hp.mul (isPositiveDefiniteSub_cosh_mul_div_cosh_mul_iff.mpr hz)

/-- **Odlyzko's strip criterion** in the normalization of the discriminant explicit formula.
The transform of `f(x)/cosh(x/2)` has nonnegative real part on the closed critical strip. -/
theorem re_integral_div_cosh_mul_exp_nonneg_of_re_mem_Icc
    (hp : IsPositiveDefiniteSub f) (hc : Continuous f)
    {s : ℂ} (hs : s.re ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ (∫ x : ℝ, f x / (cosh (x / 2) : ℂ) * Complex.exp ((s - 1 / 2) * x)).re := by
  have hz : |(s - 1 / 2).re| ≤ |(1 / 2 : ℝ)| := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_le]
    norm_num
    constructor <;> linarith [hs.1, hs.2]
  simpa only [one_div, inv_mul_eq_div] using hp.re_integral_div_cosh_mul_exp_nonneg hc hz

end TauCeti.IsPositiveDefiniteSub
