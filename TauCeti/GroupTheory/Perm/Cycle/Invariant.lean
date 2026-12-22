/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Functions invariant along a cycle away from one point

A function `f` with `f (σ z) = f z` for every `z` is constant on the orbits of the permutation
`σ` (`Equiv.Perm.SameCycle.apply_eq_of_apply_eq`). On a finite type one exception is harmless:
if `f (σ z) = f z` for every `z ≠ y`, then `f` is constant on the orbit of `y`, since the orbit
from any of its points reaches `y` before it crosses the exceptional step from `y` to `σ y`. This
is how the coefficient of a `1`-chain without corners along a closed curve, read along the
successive segments of the curve, is seen to be the same on every segment, given that it does not
change at any point but one.
-/

public section

namespace Equiv.Perm.SameCycle

variable {α : Type*} {β : Sort*} {σ : Equiv.Perm α} {x y : α} {f : α → β}

/-- A function invariant under one application of a finite permutation at every point other than
`y` takes the value it has at `y` everywhere on the orbit of `y`. -/
theorem apply_eq_of_forall_ne_apply_eq [Finite α] (hσ : σ.SameCycle x y)
    (hf : ∀ z, z ≠ y → f (σ z) = f z) : f x = f y := by
  obtain ⟨k, hk⟩ := hσ.exists_nat_pow_eq
  clear hσ
  induction k generalizing x with
  | zero => rw [← hk, pow_zero, Equiv.Perm.one_apply]
  | succ k ih =>
    by_cases hxy : x = y
    · rw [hxy]
    · rw [← hf x hxy]
      exact ih (by rwa [pow_succ, Equiv.Perm.mul_apply] at hk)

end Equiv.Perm.SameCycle
