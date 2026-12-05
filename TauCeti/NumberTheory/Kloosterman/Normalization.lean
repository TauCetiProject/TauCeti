/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Basic

/-!
# Half-twist normalization for Kloosterman sheaves

For a chosen square root `c` of the base field cardinality `q`, the degree-`d`
Frobenius scalar of the half twist is `c⁻¹ ^ d`. The lemma
`inv_pow_sq_of_sq_eq` identifies its square with the Tate twist scalar `q⁻¹ ^ d`.
For a further extension of degree `e`, `pow_mul` gives the scalar at degree `d * e`.
-/

public section

namespace TauCeti.Kloosterman

/-- If `c ^ 2 = q`, the square of the degree-`d` half-twist scalar `c⁻¹ ^ d` is the
Tate twist scalar `q⁻¹ ^ d`. -/
theorem inv_pow_sq_of_sq_eq {M : Type*} [DivisionMonoid M] {c q : M}
    (hc : c ^ 2 = q) (d : ℕ) : (c⁻¹ ^ d) ^ 2 = q⁻¹ ^ d := by
  rw [← pow_mul, pow_mul', inv_pow, hc]

end TauCeti.Kloosterman
