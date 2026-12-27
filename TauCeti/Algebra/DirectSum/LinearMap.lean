/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module

/-!
# Values of linear maps out of a direct sum

A linear map `f` out of `⨁ i, M i` is determined by its values on the summands: `f x` is the sum of
the `f (xᵢ)` over the support of `x`.

## Main results

* `TauCeti.DirectSum.linearMap_apply_eq_sum_support`: this formula.
-/

public section

open scoped DirectSum

namespace TauCeti.DirectSum

variable {R ι : Type*} {M : ι → Type*} [Semiring R] [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]

/-- The value of a linear map `f` on an element `x` of a direct sum is the sum of the values of `f`
on the components of `x`. -/
theorem linearMap_apply_eq_sum_support [DecidableEq ι] [∀ (i : ι) (m : M i), Decidable (m ≠ 0)]
    {P : Type*} [AddCommMonoid P] [Module R P] (f : (⨁ i, M i) →ₗ[R] P) (x : ⨁ i, M i) :
    f x = ∑ i ∈ DFinsupp.support x, f (DirectSum.lof R ι M i (x i)) := by
  conv_lhs => rw [← DirectSum.sum_support_of x, map_sum]
  simp only [DirectSum.lof_eq_of]

end TauCeti.DirectSum
