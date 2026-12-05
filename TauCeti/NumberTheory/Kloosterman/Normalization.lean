/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Basic

/-!
# Half-twist normalization for Kloosterman sheaves

The scalar `halfTwistScalar c d` is the action of degree-`d` Frobenius on the half twist
associated to a chosen square root `c` of the base field cardinality. The laws
`halfTwistScalar_sq` and `halfTwistScalar_tower` identify its square with the Tate twist
scalar and describe its behavior in a tower of constant extensions.
-/

public section

namespace TauCeti.Kloosterman

variable {M : Type*}

/-- The degree-`d` half-twist Frobenius scalar `(c⁻¹)^d` for the chosen square root `c`
of the base field cardinality. -/
def halfTwistScalar [Monoid M] [Inv M] (c : M) (d : ℕ) : M := c⁻¹ ^ d

/-- The degree-`d` half-twist scalar is the `d`th power of `c⁻¹`. -/
@[simp] theorem halfTwistScalar_def [Monoid M] [Inv M] (c : M) (d : ℕ) :
    halfTwistScalar c d = c⁻¹ ^ d := by
  rfl

/-- If `c ^ 2 = q`, the square of the degree-`d` half twist is the Tate twist scalar
`(q⁻¹)^d`. -/
theorem halfTwistScalar_sq [DivisionMonoid M] {c q : M} (hc : c ^ 2 = q) (d : ℕ) :
    halfTwistScalar c d ^ 2 = q⁻¹ ^ d := by
  have hInv : c⁻¹ ^ 2 = q⁻¹ := (inv_pow c 2).trans (congrArg Inv.inv hc)
  calc
    halfTwistScalar c d ^ 2 = (c⁻¹ ^ 2) ^ d := by
      rw [halfTwistScalar, ← pow_mul, pow_mul']
    _ = q⁻¹ ^ d := congrArg (· ^ d) hInv

/-- Raising the degree-`d` half-twist scalar to the degree `e` of a further constant
extension gives the scalar at degree `d * e`. -/
theorem halfTwistScalar_tower [Monoid M] [Inv M] (c : M) (d e : ℕ) :
    halfTwistScalar c d ^ e = halfTwistScalar c (d * e) := by
  rw [halfTwistScalar, halfTwistScalar, pow_mul]

end TauCeti.Kloosterman
