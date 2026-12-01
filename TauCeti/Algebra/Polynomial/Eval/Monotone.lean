/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Canonical
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# Monotonicity of evaluation over a canonically ordered semiring

Over a canonically ordered semiring such as `ℕ`, every coefficient of a polynomial is
nonnegative, so evaluation is monotone: `p.eval a ≤ p.eval b` for `a ≤ b`. Bounds of the form
`p.eval n` with `p : Polynomial ℕ`, as for polynomial-time computations, are therefore monotone
in `n`.
-/

public section

namespace Polynomial

variable {R : Type*} [Semiring R] [PartialOrder R] [CanonicallyOrderedAdd R]

/-- Over a canonically ordered semiring, evaluation of a polynomial is monotone. -/
theorem eval_mono (p : R[X]) : Monotone fun x ↦ p.eval x := by
  intro a b hab
  simp only [eval_eq_sum_range]
  gcongr

end Polynomial
