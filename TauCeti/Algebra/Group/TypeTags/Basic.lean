/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.TypeTags.Basic

/-!
# Basic lemmas for `Multiplicative`

This file records subtraction-form identities for multiplying `Multiplicative.ofAdd` by an inverse
element in `Multiplicative α`.

## Main results

* `Multiplicative.ofAdd_mul_inv`: `ofAdd x * a⁻¹ = ofAdd (x - a.toAdd)` in any `SubNegMonoid`.
* `Multiplicative.inv_mul_ofAdd`: `a⁻¹ * ofAdd x = ofAdd (x - a.toAdd)` in any
  `SubtractionCommMonoid`.
-/

public section

namespace Multiplicative

/-- Multiplying `ofAdd x` on the right by `a⁻¹` subtracts `a.toAdd` from `x`. -/
theorem ofAdd_mul_inv {α : Type*} [SubNegMonoid α] (x : α) (a : Multiplicative α) :
    ofAdd x * a⁻¹ = ofAdd (x - a.toAdd) := by
  rw [← div_eq_mul_inv, ofAdd_sub, ofAdd_toAdd]

/-- In a commutative setting, multiplying `a⁻¹` on the left of `ofAdd x` subtracts `a.toAdd`
from `x`. -/
theorem inv_mul_ofAdd {α : Type*} [SubtractionCommMonoid α] (a : Multiplicative α) (x : α) :
    a⁻¹ * ofAdd x = ofAdd (x - a.toAdd) := by
  rw [mul_comm, ofAdd_mul_inv]

end Multiplicative
