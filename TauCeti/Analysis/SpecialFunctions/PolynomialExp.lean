/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.SpecialFunctions.PolynomialExp
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Algebra.Polynomial

/-!
# Polynomials times a decaying exponential

For a real polynomial `P` and `c > 0`, the function `P(x) e^{-cx}` tends to `0` at `+∞` and is
integrable on every half-line `(a, ∞)`. These are the versions with `e^{cx}` of Mathlib's
`Polynomial.tendsto_div_exp_atTop`.

## Main statements

* `Polynomial.tendsto_eval_mul_exp_neg_mul_atTop`: `P(x) e^{-cx} → 0` as `x → ∞`.
* `Polynomial.integrableOn_eval_mul_exp_neg_mul_Ioi`: `P(x) e^{-cx}` is integrable on `(a, ∞)`.
* `Real.integral_Ioi_mul_exp_neg_mul`: `∫_a^∞ x e^{-cx} dx = (a / c + 1 / c²) e^{-ca}`.
-/

public section

open Filter MeasureTheory Real Set Asymptotics

open scoped Topology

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

end Polynomial

/-- For `c > 0`, the integral of `x e^{-cx}` over the half-line `(a, ∞)` is
`(a / c + 1 / c²) e^{-ca}`. -/
theorem Real.integral_Ioi_mul_exp_neg_mul (a : ℝ) {c : ℝ} (hc : 0 < c) :
    ∫ x in Ioi a, x * exp (-c * x) = (a / c + 1 / c ^ 2) * exp (-c * a) := by
  have hint := Polynomial.integrableOn_eval_mul_exp_neg_mul_Ioi Polynomial.X a hc
  have hlim := (Polynomial.C (-c⁻¹) * Polynomial.X -
    Polynomial.C (1 / c ^ 2)).tendsto_eval_mul_exp_neg_mul_atTop hc
  simp only [Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
    at hint hlim
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ ↦ ?_) hint hlim]
  · ring
  · refine ((((hasDerivAt_id' x).const_mul (-c⁻¹)).sub_const (1 / c ^ 2)).fun_mul
      ((hasDerivAt_id' x).const_mul (-c)).exp).congr_deriv ?_
    field_simp
    ring
