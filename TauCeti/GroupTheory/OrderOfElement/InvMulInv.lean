/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.OrderOfElement

/-!
# The order of a product of inverses

In a group, `a⁻¹ * b⁻¹` is the inverse of `b * a`, which is conjugate to `a * b`. So `a⁻¹ * b⁻¹`
and `a * b` have the same order, although they are in general neither equal nor inverse to each
other. This carries the order of a product of two generators over to the inverses of the
generators, for example when a presentation written for left-to-right products is checked in a
group of permutations, which Mathlib composes from right to left.

## Main results

* `TauCeti.orderOf_inv_mul_inv`, and its additive counterpart: `a⁻¹ * b⁻¹` has the same order as
  `a * b`.
-/

public section

namespace TauCeti

/-- The product of the inverses of two elements of a group, in the same order, has the order of
their product: `a⁻¹ * b⁻¹` is the inverse of `b * a`, which is conjugate to `a * b`. -/
@[to_additive /-- The sum of the negatives of two elements of an additive group, in the same
order, has the additive order of their sum. -/]
theorem orderOf_inv_mul_inv {G : Type*} [Group G] (a b : G) :
    orderOf (a⁻¹ * b⁻¹) = orderOf (a * b) := by
  rw [← mul_inv_rev, orderOf_inv]
  exact SemiconjBy.orderOf_eq a (mul_assoc a b a).symm

end TauCeti
