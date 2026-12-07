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
-/

public section

namespace Polynomial

variable {R : Type*} [Semiring R] [PartialOrder R] [CanonicallyOrderedAdd R]

/-- Over a canonically ordered semiring, evaluation of a polynomial is monotone. -/
theorem eval_monotone (p : R[X]) : Monotone fun x ↦ p.eval x := by
  intro a b hab
  simp only [eval_eq_sum_range]
  gcongr

/-- Over a canonically ordered semiring, at a point `a ≥ 1` a polynomial is at most its value at
`1` times `a ^ natDegree`. -/
theorem eval_le_eval_one_mul_pow_natDegree (p : R[X]) {a : R} (ha : 1 ≤ a) :
    p.eval a ≤ p.eval 1 * a ^ p.natDegree := by
  simp only [eval_eq_sum_range, one_pow, mul_one, Finset.sum_mul]
  gcongr with i hi
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)

end Polynomial
