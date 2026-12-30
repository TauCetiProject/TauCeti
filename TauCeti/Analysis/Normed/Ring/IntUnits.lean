/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic

/-!
# Norm of integer units in a normed ring

The cast of an integer unit has extended norm one in a ring whose multiplicative identity
has norm one.
-/

public section

namespace TauCeti

/-- The cast of a sign to a seminormed ring with `‖1‖ = 1` has extended norm `1`. -/
@[simp]
theorem eNorm_intCast_units {α : Type*} [SeminormedRing α] [NormOneClass α] (ε : ℤˣ) :
    ‖((ε : ℤ) : α)‖ₑ = 1 := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp

end TauCeti
