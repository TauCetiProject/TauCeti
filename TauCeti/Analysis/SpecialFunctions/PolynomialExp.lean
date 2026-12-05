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
import Mathlib.Analysis.SpecialFunctions.PolynomialExp
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Topology.Algebra.Polynomial

/-!
# Polynomials times a decaying exponential

For a real polynomial `P` and `c > 0`, the function `P(x) e^{-cx}` tends to `0` at `+∞` and is
integrable on every half-line `(a, ∞)`. These are the versions with `e^{cx}` of Mathlib's
`Polynomial.tendsto_div_exp_atTop`.

## Main statements

* `Polynomial.tendsto_eval_mul_exp_neg_mul_atTop`: `P(x) e^{-cx} → 0` as `x → ∞`.
* `Polynomial.integrableOn_eval_mul_exp_neg_mul_Ioi`: `P(x) e^{-cx}` is integrable on `(a, ∞)`.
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
