/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Analysis.Complex.Polynomial.Conjugation

/-!
# Real polynomials at a point in polar form

For a real polynomial `P = ∑ pₙ Xⁿ` and real `r`, `θ`, the value of `P` at `r e^{iθ}` is
`∑ pₙ rⁿ e^{inθ}`. Hence the modulus of `e^{P}` there, relative to its value `e^{P(r)}` at the real
point `r`, is `exp(-∑ pₙ rⁿ (1 - cos nθ))`.

## Main results

* `Polynomial.aeval_ofReal_mul_exp_mul_I`: `P(r e^{iθ}) = ∑ pₙ rⁿ e^{inθ}`.
* `Polynomial.exp_aeval_ofReal`: `e^{P(r)}` is the real exponential of `P(r)`.
* `Polynomial.norm_exp_aeval_ofReal_mul_exp_mul_I`:
  `‖e^{P(r e^{iθ})}‖ = e^{P(r)} exp(-∑ pₙ rⁿ (1 - cos nθ))`.
-/

public section

open Complex

namespace Polynomial

/-- The value of a real polynomial `P` at `r e^{iθ}` is `∑ pₙ rⁿ e^{inθ}`, summed over the support
of `P`. -/
theorem aeval_ofReal_mul_exp_mul_I (P : ℝ[X]) (r θ : ℝ) :
    aeval ((r : ℂ) * exp (θ * I)) P =
      ∑ n ∈ P.support, ((P.coeff n * r ^ n : ℝ) : ℂ) * exp ((n * θ : ℝ) * I) := by
  rw [aeval_def, eval₂_eq_sum, Polynomial.sum_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [mul_pow, ← exp_natCast_mul, Complex.coe_algebraMap]
  push_cast
  ring_nf

/-- The exponential of a real polynomial `P` at a real point `r` is the real number `e^{P(r)}`. -/
theorem exp_aeval_ofReal (P : ℝ[X]) (r : ℝ) :
    exp (aeval (r : ℂ) P) = (Real.exp (P.eval r) : ℂ) := by
  rw [← ofReal_aeval, coe_aeval_eq_eval, ofReal_exp]

/-- The modulus of the exponential of a real polynomial `P = ∑ pₙ Xⁿ` at `r e^{iθ}` is
`e^{P(r)} exp(-∑ pₙ rⁿ (1 - cos nθ))`. -/
theorem norm_exp_aeval_ofReal_mul_exp_mul_I (P : ℝ[X]) (r θ : ℝ) :
    ‖exp (aeval ((r : ℂ) * exp (θ * I)) P)‖ = Real.exp (P.eval r) *
      Real.exp (-∑ n ∈ P.support, P.coeff n * r ^ n * (1 - Real.cos (n * θ))) := by
  rw [norm_exp, ← Real.exp_add, aeval_ofReal_mul_exp_mul_I, re_sum, eval_eq_sum,
    Polynomial.sum_def]
  congr 1
  simp only [re_ofReal_mul, exp_ofReal_mul_I_re, mul_sub, mul_one, Finset.sum_sub_distrib]
  ring

end Polynomial
