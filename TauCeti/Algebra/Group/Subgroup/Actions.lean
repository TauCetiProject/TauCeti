/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Actions

/-!
# Actions of nested subgroups

The restrictions of a group action to two nested subgroups agree on the smaller subgroup.
-/

public section

/-- Inclusion into a larger subgroup preserves the action of each element. -/
@[simp]
theorem Subgroup.inclusion_smul {G X : Type*} [Group G] [MulAction G X] {U H : Subgroup G}
    (h : U ≤ H) (u : U) (x : X) : Subgroup.inclusion h u • x = u • x := by
  rw [Subgroup.smul_def, Subgroup.smul_def u, Subgroup.coe_inclusion]
