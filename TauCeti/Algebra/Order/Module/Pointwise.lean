/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Set
public import Mathlib.Order.Defs.PartialOrder

/-!
# Dilates of sets by nonnegative scalars

The dilate `0 • s` has no nonzero element, so a nonnegative scalar `t` for which `t • s` has one is
positive (`Set.pos_of_mem_smul_set_of_ne_zero`).
-/

public section

open scoped Pointwise

/-- If a dilate `t • s` with `0 ≤ t` contains a nonzero element, then `0 < t`. -/
theorem Set.pos_of_mem_smul_set_of_ne_zero {α β : Type*} [Zero α] [PartialOrder α] [Zero β]
    [SMulWithZero α β] {t : α} {s : Set β} {x : β} (ht : 0 ≤ t) (hx : x ∈ t • s) (hx₀ : x ≠ 0) :
    0 < t := by
  refine lt_of_le_of_ne ht ?_
  rintro rfl
  exact hx₀ (zero_smul_set_subset s hx)
