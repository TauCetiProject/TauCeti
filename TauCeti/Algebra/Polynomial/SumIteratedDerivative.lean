/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan Braams, Claude
-/
module

public import Mathlib.Algebra.Polynomial.SumIteratedDerivative
public import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Eval.SMul

/-!
# The sum of the iterated derivatives of a polynomial

Two facts about Mathlib's `Polynomial.sumIDeriv p = p + p' + p'' + ⋯`: its value at `0` in terms
of the coefficients of `p`, and its compatibility with translations.

## Main results

* `Polynomial.eval_zero_sumIDeriv`: `(sumIDeriv p)(0) = ∑ᵢ i! pᵢ`.
* `Polynomial.taylor_sumIDeriv`: `sumIDeriv` commutes with the translation `p(X) ↦ p(X + r)`.
-/

public section

open scoped Nat

namespace Polynomial

/-- The sum of the iterated derivatives of `p` takes the value `∑ᵢ i! pᵢ` at `0`. -/
theorem eval_zero_sumIDeriv {R : Type*} [Semiring R] (p : R[X]) :
    (sumIDeriv p).eval 0 = ∑ i ∈ Finset.range (p.natDegree + 1), i ! • p.coeff i := by
  rw [sumIDeriv_apply, eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← coeff_zero_eq_eval_zero, coeff_iterate_derivative, zero_add, Nat.descFactorial_self]

/-- The sum of the iterated derivatives of `Xⁿ` takes the value `n!` at `0`. -/
@[simp]
theorem eval_zero_sumIDeriv_X_pow {R : Type*} [Semiring R] (n : ℕ) :
    (sumIDeriv (X ^ n : R[X])).eval 0 = n ! := by
  nontriviality R
  rw [eval_zero_sumIDeriv, natDegree_X_pow, Finset.sum_eq_single_of_mem n (by simp)]
  · simp
  · intro i _ hi
    simp [coeff_X_pow, hi]

/-- The sum of the iterated derivatives commutes with the translation `p(X) ↦ p(X + r)`. -/
theorem taylor_sumIDeriv {R : Type*} [Semiring R] (r : R) (p : R[X]) :
    taylor r (sumIDeriv p) = sumIDeriv (taylor r p) := by
  -- Mathlib's `taylor_derivative` is the first step over a commutative semiring
  have h : Function.Semiconj (taylor r) (derivative (R := R)) derivative := fun q ↦ by
    ext n
    rw [coeff_derivative, taylor_coeff, taylor_coeff, ← hasseDeriv_one, ← LinearMap.comp_apply,
      hasseDeriv_comp, LinearMap.smul_apply, eval_smul, Nat.choose_symm_add, Nat.choose_one_right,
      nsmul_eq_mul, Nat.cast_comm, Nat.cast_add, Nat.cast_one]
  simp only [sumIDeriv_apply, natDegree_taylor, map_sum, (h.iterate_right _).eq]

end Polynomial
