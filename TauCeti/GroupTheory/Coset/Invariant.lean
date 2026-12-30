/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Coset.Basic

/-!
# Functions constant on left cosets

A function invariant under right multiplication by a subgroup restricts to a constant function
on each left coset. The `Set.EqOn` form lets us use the value at a representative in calculations
restricted to that coset.
-/

public section

open scoped Pointwise

namespace QuotientGroup

/-- A function invariant under right multiplication by `K` equals its value at `a` on the
left coset `a • K`. -/
theorem eqOn_const_leftCoset {G E : Type*} [Group G] {K : Subgroup G} {f : G → E}
    (hfK : ∀ a, ∀ u ∈ K, f (a * u) = f a) (a : G) :
    Set.EqOn (fun _ ↦ f a) f (a • (K : Set G)) := by
  intro g hg
  rw [← hfK a _ ((mem_leftCoset_iff a).mp hg), mul_inv_cancel_left]

end QuotientGroup
