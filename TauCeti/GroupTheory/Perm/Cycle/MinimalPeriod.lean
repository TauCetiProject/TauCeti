/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Data.Set.Card
import TauCeti.GroupTheory.Perm.Basic

/-!
# Minimal periods of permutations along a bijection of cycles

The minimal period of a point `x` under a permutation `σ` is the number of points on the cycle of
`σ` through `x`. So an equivalence `f` that sends the cycle of `σ` through `x` onto the cycle of
`τ` through `f x` preserves the minimal period.

## Main statements

* `Equiv.Perm.minimalPeriod_eq_of_forall_sameCycle_iff`: if `σ.SameCycle x y` holds exactly when
  `τ.SameCycle (f x) (f y)` holds, then `x` and `f x` have the same minimal period.
-/

public section

open Function

namespace Equiv.Perm

variable {α β : Type*} {σ : Perm α} {τ : Perm β}

/-- An equivalence `f` that sends the cycle of `σ` through `x` onto the cycle of `τ` through `f x`
preserves the minimal period: both periods count the points of these cycles. If the cycles are
infinite, then both sides are `0`. -/
theorem minimalPeriod_eq_of_forall_sameCycle_iff (f : α ≃ β) {x : α}
    (h : ∀ y, σ.SameCycle x y ↔ τ.SameCycle (f x) (f y)) :
    minimalPeriod σ x = minimalPeriod τ (f x) := by
  rw [← ncard_setOf_sameCycle, ← ncard_setOf_sameCycle,
    ← Set.ncard_image_of_injective _ f.injective]
  congr 1
  ext z
  obtain ⟨y, rfl⟩ := f.surjective z
  simp only [f.injective.mem_set_image, Set.mem_ofPred_eq]
  exact h y

end Equiv.Perm
