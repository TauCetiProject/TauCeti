/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Basic

/-!
# Integer powers in division monoids

## Main results

* `TauCeti.zpow_neg_natCast_mul`: in a division monoid, `x ^ (-(s * a)) = (x ^ (-a)) ^ s` for
  `s : ℕ` and `a : ℤ`.
-/

public section

namespace TauCeti

/-- In a division monoid, the power `x ^ (-(s * a))` with `s : ℕ` is the `s`-th power of
`x ^ (-a)`. -/
@[to_additive neg_natCast_mul_zsmul /-- In a subtraction monoid, the multiple `(-(s * a)) • x`
with `s : ℕ` is `s` times `(-a) • x`. -/]
theorem zpow_neg_natCast_mul {M : Type*} [DivisionMonoid M] (x : M) (s : ℕ) (a : ℤ) :
    x ^ (-(s * a)) = (x ^ (-a)) ^ s := by
  rw [← Int.mul_neg, zpow_mul', zpow_natCast]

end TauCeti
