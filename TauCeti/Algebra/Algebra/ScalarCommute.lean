/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Basic

/-!
# Products of scalar-commuting elements of an algebra

If `x` moves past `u` with the scalar factor `c` and past `v` with the factor `d`, then it moves
past `u * v` with the factor `c * d`. The case of powers is `TauCeti.mul_pow_of_mul_eq_smul_mul`.

## Main results

* `TauCeti.mul_mul_of_mul_eq_smul_mul`: the statement for a product of two elements.
-/

public section

namespace TauCeti

/-- If `x * u = c • (u * x)` and `x * v = d • (v * x)` in an `R`-algebra, then
`x * (u * v) = (c * d) • (u * v * x)`. -/
theorem mul_mul_of_mul_eq_smul_mul {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    {c d : R} {x u v : A} (hu : x * u = c • (u * x)) (hv : x * v = d • (v * x)) :
    x * (u * v) = (c * d) • (u * v * x) := by
  rw [← mul_assoc, hu, smul_mul_assoc, mul_assoc u x v, hv, mul_smul_comm, smul_smul, mul_assoc]

end TauCeti
