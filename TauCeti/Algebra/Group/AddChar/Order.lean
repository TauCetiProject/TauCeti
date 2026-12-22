/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.GroupTheory.OrderOfElement

/-!
# Values of additive characters are roots of unity

For an additive character `ψ` of an additive group `A`, every value `ψ a` is a root of unity of
order dividing `Nat.card A`, as `Nat.card A • a = 0` by Lagrange's theorem. When `A` is infinite,
`Nat.card A = 0` and the statement is trivial.

## Main results

* `AddChar.pow_natCard_eq_one`: `ψ a ^ Nat.card A = 1`.
-/

public section

namespace AddChar

/-- The values of an additive character `ψ` of an additive group `A` are roots of unity of order
dividing `Nat.card A`: `ψ a ^ Nat.card A = ψ (Nat.card A • a) = ψ 0 = 1`. -/
theorem pow_natCard_eq_one {A M : Type*} [AddGroup A] [Monoid M] (ψ : AddChar A M) (a : A) :
    ψ a ^ Nat.card A = 1 := by
  rw [← map_nsmul_eq_pow, card_nsmul_eq_zero', map_zero_eq_one]

end AddChar
