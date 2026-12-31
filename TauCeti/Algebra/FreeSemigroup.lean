/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Free
public import Mathlib.Basic.Countable.Defs
import Mathlib.Basic.Countable.Basic
import Mathlib.Logic.Equiv.List

/-!
# Countability of free semigroups

The free semigroup on a countable type is countable. Mathlib has the corresponding instances for
free monoids and free groups.

## Main results

* `FreeSemigroup.instCountable`: `FreeSemigroup α` is countable whenever `α` is.
* `FreeAddSemigroup.instCountable`: `FreeAddSemigroup α` is countable whenever `α` is.
-/

public section

/-- The free semigroup on a countable type is countable. -/
@[to_additive /-- The free additive semigroup on a countable type is countable. -/]
instance FreeSemigroup.instCountable {α : Type*} [Countable α] : Countable (FreeSemigroup α) :=
  Function.Injective.countable (f := fun w ↦ (w.head, w.tail)) fun _ _ h ↦
    FreeSemigroup.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
