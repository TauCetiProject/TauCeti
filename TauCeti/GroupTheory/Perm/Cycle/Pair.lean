/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# A cycle on a two-element set

A permutation which is a single cycle on a set `{a, b}` of two distinct points exchanges them.

## Main statements

* `Equiv.Perm.IsCycleOn.apply_eq_of_pair`: a permutation which is a single cycle on `{a, b}`, with
  `a ≠ b`, sends `a` to `b`.
-/

public section

namespace Equiv.Perm.IsCycleOn

variable {α : Type*} {f : Equiv.Perm α} {a b : α}

/-- A permutation which is a single cycle on a set `{a, b}` of two distinct points sends `a` to
`b`. Since `{a, b} = {b, a}`, it also sends `b` to `a`. -/
theorem apply_eq_of_pair (hf : f.IsCycleOn {a, b}) (hab : a ≠ b) : f a = b := by
  have hmem : a ∈ ({a, b} : Set α) := Set.mem_insert a {b}
  rcases hf.1.mapsTo hmem with h | h
  · exact absurd h (hf.apply_ne (Set.nontrivial_pair hab) hmem)
  · exact h

end Equiv.Perm.IsCycleOn
