/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan Braams, Claude
-/
module

public import Mathlib.Algebra.Polynomial.SumIteratedDerivative
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import TauCeti.Algebra.Polynomial.SumIteratedDerivative
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Integrals of a polynomial against the exponential weight

For a polynomial `p` with real or complex coefficients, `p(t) e⁻ᵗ` is integrable on `(0, ∞)` and
its integral is the value at `0` of `p + p' + p'' + ⋯`, that is `∑ᵢ i! pᵢ`.

## Main results

* `Polynomial.integrableOn_eval_mul_exp_neg_Ioi`: the integrability.
* `Polynomial.integral_eval_mul_exp_neg_Ioi`: the integral, as `(sumIDeriv p)(0)`.
* `Polynomial.integral_eval_add_mul_exp_neg_Ioi`: its translate, `∫₀^∞ p(t + a) e⁻ᵗ dt` is the
  value of `p + p' + p'' + ⋯` at `a`.
-/

public section

open MeasureTheory Set

namespace Polynomial

variable {𝕜 : Type*} [RCLike 𝕜]

/-- A monomial times `e⁻ᵗ` is integrable on `(0, ∞)`. -/
private theorem integrableOn_coeff_mul_pow_mul_exp_neg_Ioi (a : 𝕜) (n : ℕ) :
    Integrable (fun t : ℝ ↦ a * ((t ^ n * Real.exp (-t) : ℝ) : 𝕜)) (volume.restrict (Ioi 0)) := by
  simpa using (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi n one_pos).ofReal.const_mul a

/-- The value of `p(t) e⁻ᵗ` as a sum over the coefficients. -/
private theorem eval_mul_exp_neg_eq_sum (p : 𝕜[X]) (t : ℝ) :
    p.eval (t : 𝕜) * (Real.exp (-t) : 𝕜) = ∑ i ∈ Finset.range (p.natDegree + 1),
      p.coeff i * ((t ^ i * Real.exp (-t) : ℝ) : 𝕜) := by
  rw [eval_eq_sum_range, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  push_cast
  ring

/-- A polynomial times `e⁻ᵗ` is integrable on `(0, ∞)`. -/
theorem integrableOn_eval_mul_exp_neg_Ioi (p : 𝕜[X]) :
    IntegrableOn (fun t : ℝ ↦ p.eval (t : 𝕜) * (Real.exp (-t) : 𝕜)) (Ioi 0) := by
  simp only [eval_mul_exp_neg_eq_sum]
  exact integrable_finsetSum _ fun i _ ↦ integrableOn_coeff_mul_pow_mul_exp_neg_Ioi _ i

/-- The integral of `p(t) e⁻ᵗ` over `(0, ∞)` is the value of `p + p' + p'' + ⋯` at `0`. -/
theorem integral_eval_mul_exp_neg_Ioi (p : 𝕜[X]) :
    ∫ t in Ioi (0 : ℝ), p.eval (t : 𝕜) * (Real.exp (-t) : 𝕜) = (sumIDeriv p).eval 0 := by
  simp only [eval_mul_exp_neg_eq_sum]
  rw [integral_finsetSum _ fun i _ ↦ integrableOn_coeff_mul_pow_mul_exp_neg_Ioi _ i,
    eval_zero_sumIDeriv]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h := TauCeti.integral_pow_mul_exp_neg_mul_Ioi i one_pos
  simp only [one_mul, one_pow, div_one] at h
  rw [integral_const_mul, integral_ofReal, h, RCLike.ofReal_natCast, nsmul_eq_mul]
  ring

/-- The integral of `p(t + a) e⁻ᵗ` over `(0, ∞)` is the value of `p + p' + p'' + ⋯` at `a`. -/
theorem integral_eval_add_mul_exp_neg_Ioi (p : 𝕜[X]) (a : 𝕜) :
    ∫ t in Ioi (0 : ℝ), p.eval ((t : 𝕜) + a) * (Real.exp (-t) : 𝕜) = (sumIDeriv p).eval a := by
  have h := integral_eval_mul_exp_neg_Ioi (taylor a p)
  rw [← taylor_sumIDeriv] at h
  simpa only [taylor_eval, zero_add] using h

end Polynomial
