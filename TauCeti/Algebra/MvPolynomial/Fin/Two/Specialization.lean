/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.Fin.VecNotation

/-!
# Specializations of polynomials in two variables

Substituting a constant for one variable of `P ∈ R[X₀, X₁]` and the polynomial variable for the
other gives a polynomial in one variable: `P(a, ·) = P(C a, X)` and `P(·, b) = P(X, C b)`. This
file records that these specializations evaluate to the values of `P`.

## Main results

* `MvPolynomial.eval_aeval_C_X`: `P(C a, X)` evaluated at `b` is `P(a, b)`.
* `MvPolynomial.eval_aeval_X_C`: `P(X, C b)` evaluated at `a` is `P(a, b)`.
-/

public section

namespace MvPolynomial

variable {R : Type*} [CommSemiring R]

/-- The specialization `P(a, ·)` of a polynomial in two variables, evaluated at `b`, is
`P(a, b)`. -/
theorem eval_aeval_C_X (a b : R) (P : MvPolynomial (Fin 2) R) :
    (aeval ![Polynomial.C a, Polynomial.X] P).eval b = eval ![a, b] P := by
  rw [← Polynomial.coe_aeval_eq_eval, comp_aeval_apply, ← aeval_eq_eval]
  refine congrArg (fun v ↦ aeval v P) (funext fun i ↦ ?_)
  fin_cases i <;> simp

/-- The specialization `P(·, b)` of a polynomial in two variables, evaluated at `a`, is
`P(a, b)`. -/
theorem eval_aeval_X_C (a b : R) (P : MvPolynomial (Fin 2) R) :
    (aeval ![Polynomial.X, Polynomial.C b] P).eval a = eval ![a, b] P := by
  rw [← Polynomial.coe_aeval_eq_eval, comp_aeval_apply, ← aeval_eq_eval]
  refine congrArg (fun v ↦ aeval v P) (funext fun i ↦ ?_)
  fin_cases i <;> simp

end MvPolynomial
