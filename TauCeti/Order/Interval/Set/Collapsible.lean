/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Interval.Set.Basic

/-!
# Collapsible sets

In a linear order, a set `U` is collapsible when no single missing point separates two intervals of
`U`: whenever `a < b < c` and both `Ioo a b` and `Ioo b c` lie in `U`, so does `b`
(`Set.IsCollapsible`).

## Main declarations

* `Set.IsCollapsible`: no single missing point separates two intervals of the set.
-/

public section

namespace Set

variable {α : Type*} [LinearOrder α]

/-- A set `U` of a linear order is collapsible if no single missing point separates two intervals
of it: whenever `a < b < c` and both `Ioo a b` and `Ioo b c` lie in `U`, so does `b`. For an open
subset of `(0, 1)`, this means that no two connected components of `U` share an endpoint. -/
def IsCollapsible (U : Set α) : Prop :=
  ∀ ⦃a b c : α⦄, a < b → b < c → Ioo a b ⊆ U → Ioo b c ⊆ U → b ∈ U

/-- Characteristic description of `Set.IsCollapsible`. -/
lemma isCollapsible_def {U : Set α} :
    IsCollapsible U ↔ ∀ ⦃a b c : α⦄, a < b → b < c → Ioo a b ⊆ U → Ioo b c ⊆ U → b ∈ U :=
  Iff.rfl

end Set
