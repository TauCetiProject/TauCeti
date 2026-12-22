/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.SumIteratedDerivative
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.SpecialFunctions.PolynomialExp
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Polynomials times a decaying exponential

For a real polynomial `P` and `c > 0`, the function `P(x) e^{-cx}` tends to `0` at `+∞` and is
integrable on every half-line `(a, ∞)`. These are the versions with `e^{cx}` of Mathlib's
`Polynomial.tendsto_div_exp_atTop`.

For a complex polynomial `P` and `a : ℂ`, the integral `∫₀^∞ P(t + a) e^{-t} dt` is the sum
`P(a) + P'(a) + P''(a) + ⋯` of all derivatives of `P` at `a`, that is, Mathlib's
`Polynomial.sumIDeriv P` evaluated at `a`. At `a = 0` this is `∑ₖ k! cₖ` for `P = ∑ₖ cₖ Xᵏ`, by
Euler's integral `∫₀^∞ tᵏ e^{-t} dt = k!`. It turns integrals of polynomials against `e^{-t}` into
algebra, for instance Perron's integrals for the Padé approximants of the exponential.

## Main statements

* `Polynomial.tendsto_eval_mul_exp_neg_mul_atTop`: `P(x) e^{-cx} → 0` as `x → ∞`.
* `Polynomial.integrableOn_eval_mul_exp_neg_mul_Ioi`: `P(x) e^{-cx}` is integrable on `(a, ∞)`.
* `Polynomial.integral_eval_add_mul_exp_neg_Ioi`: `∫₀^∞ P(t + a) e^{-t} dt = (sumIDeriv P)(a)`
  for a complex polynomial `P`.
-/

public section

open Filter MeasureTheory Real Set Asymptotics

open scoped Topology Nat

namespace Polynomial

/-- For a real polynomial `P` and `c > 0`, `P(x) e^{-cx}` tends to `0` as `x → ∞`. -/
theorem tendsto_eval_mul_exp_neg_mul_atTop (p : ℝ[X]) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x ↦ p.eval x * exp (-c * x)) atTop (𝓝 0) := by
  refine ((p.comp (C c⁻¹ * X)).tendsto_div_exp_atTop.comp
    (tendsto_id.const_mul_atTop hc)).congr fun x ↦ ?_
  simp [inv_mul_cancel_left₀ hc.ne', div_eq_mul_inv, ← exp_neg]

/-- For a real polynomial `P` and `c > 0`, `P(x) e^{-cx}` is integrable on every half-line
`(a, ∞)`. -/
theorem integrableOn_eval_mul_exp_neg_mul_Ioi (p : ℝ[X]) (a : ℝ) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun x ↦ p.eval x * exp (-c * x)) (Ioi a) := by
  refine integrable_of_isBigO_exp_neg (half_pos hc)
    (p.continuous.mul (continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn ?_
  have h := ((p.tendsto_eval_mul_exp_neg_mul_atTop (half_pos hc)).isBigO_one ℝ).mul
    (isBigO_refl (fun x ↦ exp (-(c / 2) * x)) atTop)
  refine (h.congr_left fun x ↦ ?_).trans (by simp only [one_mul]; exact isBigO_refl _ _)
  rw [mul_assoc, ← exp_add]
  congr 2
  ring

/-- For a complex polynomial `P` and `a : ℂ`, `∫₀^∞ P(t + a) e^{-t} dt` is the sum of all
derivatives of `P` at `a`, `sumIDeriv P` evaluated at `a`. -/
theorem integral_eval_add_mul_exp_neg_Ioi (p : ℂ[X]) (a : ℂ) :
    ∫ t in Ioi (0 : ℝ), p.eval (t + a) * (rexp (-t) : ℂ) = (sumIDeriv p).eval a := by
  -- Expand `P(t + a)` in powers of `t` through the Taylor coefficients of `P` at `a`.
  have hint (k : ℕ) : Integrable (fun t : ℝ ↦
      (taylor a p).coeff k * ((t ^ k * rexp (-(1 * t)) : ℝ) : ℂ)) (volume.restrict (Ioi 0)) :=
    (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi k one_pos).ofReal.const_mul _
  calc ∫ t in Ioi (0 : ℝ), p.eval (t + a) * (rexp (-t) : ℂ)
      = ∫ t in Ioi (0 : ℝ), ∑ k ∈ Finset.range (p.natDegree + 1),
          (taylor a p).coeff k * ((t ^ k * rexp (-(1 * t)) : ℝ) : ℂ) := by
        congr 1
        funext t
        rw [← taylor_eval, eval_eq_sum_range, natDegree_taylor, Finset.sum_mul]
        push_cast
        simp only [one_mul, mul_assoc]
    _ = ∑ k ∈ Finset.range (p.natDegree + 1), (taylor a p).coeff k * k ! := by
        rw [integral_finsetSum _ fun k _ ↦ hint k]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [integral_const_mul, integral_complex_ofReal,
          TauCeti.integral_pow_mul_exp_neg_mul_Ioi k one_pos]
        simp
    _ = (sumIDeriv p).eval a := by
        rw [sumIDeriv_apply, eval_finsetSum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← factorial_smul_hasseDeriv, LinearMap.smul_apply, eval_smul, taylor_coeff,
          nsmul_eq_mul, mul_comm]

end Polynomial
