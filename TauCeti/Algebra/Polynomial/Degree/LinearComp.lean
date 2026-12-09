/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.ComputeDegree

/-!
# Composition with an affine polynomial does not raise the degree

The polynomial `C a - C b * X` has degree at most one, so by `Polynomial.natDegree_comp_le` the
composition `p.comp (C a - C b * X)` has degree at most `p.natDegree`. Affine changes of variable
of this form send an interval onto `[-1, 1]` and back, for example for Chebyshev polynomials.

## Main statements

* `Polynomial.natDegree_comp_C_sub_C_mul_X_le`: `(p.comp (C a - C b * X)).natDegree ≤ p.natDegree`.
-/

public section

namespace Polynomial

/-- Composition with the affine polynomial `C a - C b * X` does not raise the degree. -/
theorem natDegree_comp_C_sub_C_mul_X_le {R : Type*} [Ring R] (p : R[X]) (a b : R) :
    (p.comp (C a - C b * X)).natDegree ≤ p.natDegree := by
  have h : (C a - C b * X).natDegree ≤ 1 := by compute_degree!
  exact natDegree_comp_le.trans ((Nat.mul_le_mul_left _ h).trans_eq (mul_one _))

end Polynomial
