/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Defs

/-!
# Elements of a monoid algebra supported at a single point

In a monoid algebra `R[M]`, the element `single m r` is the product of the constant `single 1 r` and
the basis element `single m 1`. So a map that respects products is determined on `single m r` by its
values on the constants and on the basis elements.

## Main results

* `MonoidAlgebra.single_eq_single_one_mul_single_one` and its additive form
  `AddMonoidAlgebra.single_eq_single_zero_mul_single_one`: the statement above.
-/

public section

namespace MonoidAlgebra

/-- An element supported at a single point is the product of its coefficient, placed at the
identity, and the basis element there. -/
@[to_additive (dont_translate := R) _root_.AddMonoidAlgebra.single_eq_single_zero_mul_single_one
/-- An element supported at a single point is the product of its coefficient, placed at zero, and
the basis element there. -/]
theorem single_eq_single_one_mul_single_one {R M : Type*} [Semiring R] [MulOneClass M] (m : M)
    (r : R) : single m r = single 1 r * single m (1 : R) := by
  rw [single_mul_single, one_mul, mul_one]

end MonoidAlgebra
