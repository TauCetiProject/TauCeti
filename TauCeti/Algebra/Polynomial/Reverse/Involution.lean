/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Reverse

/-!
# Reversing a polynomial twice

Reversal is an involution on polynomials with nonzero constant coefficient.
-/

public section

namespace Polynomial

/-- Reversing twice recovers a polynomial with nonzero constant coefficient. -/
@[simp] theorem reverse_reverse_of_coeff_zero_ne_zero {R : Type*} [Semiring R] {f : R[X]}
    (h : f.coeff 0 ≠ 0) : f.reverse.reverse = f := by
  rw [reverse, reverse_natDegree, natTrailingDegree_eq_zero.mpr (.inr h), Nat.sub_zero,
    reverse, reflect_reflect]

end Polynomial
