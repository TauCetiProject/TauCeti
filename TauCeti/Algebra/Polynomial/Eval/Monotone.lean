/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Canonical
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# Monotonicity of evaluation over a canonically ordered semiring

Over a canonically ordered semiring such as `ℕ`, every coefficient of a polynomial is
nonnegative, so evaluation is monotone: `p.eval a ≤ p.eval b` for `a ≤ b`. Bounds of the form
`p.eval n` with `p : Polynomial ℕ`, as for polynomial-time computations, are therefore monotone
in `n`, and at `n ≥ 1` they are at most `p.eval 1 * n ^ p.natDegree`.
For general ordered coefficients the first comparison needs no sign on the constant term,
and the second needs no sign on the leading term.
-/

public section

namespace Polynomial

variable {R : Type*} [Semiring R] [Preorder R]

section Nonnegative

variable [AddLeftMono R] [PosMulMono R]

/-- Evaluation with nonnegative coefficients in positive degrees is monotone on nonnegative
arguments. The constant coefficient need not have a sign. -/
theorem eval_le_eval_of_coeff_nonneg [MulPosMono R] (p : R[X]) (hp : ∀ i ≠ 0, 0 ≤ p.coeff i)
    {a b : R} (ha : 0 ≤ a) (hab : a ≤ b) : p.eval a ≤ p.eval b := by
  simp only [eval_eq_sum_range]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hi : i = 0
  · simp [hi]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab i) (hp i hi)

/-- The degree bound needs nonnegativity only below the leading term. -/
theorem eval_le_eval_one_mul_pow_natDegree_of_coeff_nonneg [ZeroLEOneClass R]
    (p : R[X])
    (hp : ∀ i < p.natDegree, 0 ≤ p.coeff i) {a : R} (ha : 1 ≤ a) :
    p.eval a ≤ p.eval 1 * a ^ p.natDegree := by
  simp only [eval_eq_sum_range, one_pow, mul_one, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  rcases (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).eq_or_lt with h | h
  · rw [h]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha h.le) (hp i h)

end Nonnegative

variable [CanonicallyOrderedAdd R]

/-- Over a canonically ordered semiring, evaluation of a polynomial is monotone. -/
theorem eval_monotone (p : R[X]) : Monotone fun x ↦ p.eval x := by
  intro a b hab
  exact p.eval_le_eval_of_coeff_nonneg (fun _ _ ↦ zero_le) zero_le hab

/-- Over a canonically ordered semiring, at a point `a ≥ 1` a polynomial is at most its value at
`1` times `a ^ natDegree`. -/
theorem eval_le_eval_one_mul_pow_natDegree (p : R[X]) {a : R} (ha : 1 ≤ a) :
    p.eval a ≤ p.eval 1 * a ^ p.natDegree :=
  p.eval_le_eval_one_mul_pow_natDegree_of_coeff_nonneg (fun _ _ ↦ zero_le) ha

end Polynomial
