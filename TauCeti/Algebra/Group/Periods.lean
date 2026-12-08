/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.Ring.Periodic

/-!
# The group of periods of a function

For a function `f` on an additive group, `Function.periods f` is the additive subgroup of its
periods, the elements `p` with `f (z + p) = f z` for all `z`. Every element is a period of a
constant function. For a doubly periodic function on `ℂ` the periods contain a lattice, and for
a non-constant elliptic function they form a lattice
(`PeriodPair.IsEllipticFunction.exists_periodPair_periods_eq`).

## Main definitions

* `Function.periods f`: the additive subgroup of the periods of `f`.

## Main results

* `Function.mem_periods`: `p ∈ periods f ↔ Periodic f p`.
* `Function.periods_const`: every element is a period of a constant function.
-/

public section

namespace Function

variable {α β : Type*} [AddGroup α] {f : α → β} {p : α}

/-- The **periods** of a function `f` on an additive group: the additive subgroup of the `p`
with `f (z + p) = f z` for all `z`. -/
@[expose] def periods (f : α → β) : AddSubgroup α where
  carrier := {p | Periodic f p}
  add_mem' := fun ha hb ↦ ha.add_period hb
  zero_mem' := fun z ↦ by rw [add_zero]
  neg_mem' := fun ha ↦ ha.neg

/-- An element is a period of `f` exactly when `f` is periodic with that period. -/
@[simp] theorem mem_periods : p ∈ periods f ↔ Periodic f p := Iff.rfl

/-- The periods of `f`, as a set. -/
theorem coe_periods (f : α → β) : (periods f : Set α) = {p | Periodic f p} := rfl

/-- Every element is a period of a constant function. -/
@[simp] theorem periods_const (c : β) : periods (fun _ : α ↦ c) = ⊤ :=
  eq_top_iff.2 fun _ _ _ ↦ rfl

end Function
