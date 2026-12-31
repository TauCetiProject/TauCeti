/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Function.Const

/-!
# Functions constant on a set

Complements to Mathlib's `Function.IsConstOn`: a function constant on each of two sets that meet
is constant on their union (`Function.IsConstOn.union`, and `Function.isConstOn_union_iff` for the
equivalence). This is how one computes the probability that two overlapping groups of coordinates
of a random function are each constant, for instance that two pairs of people sharing a person both
share a birthday.
-/

public section

namespace Function

variable {α β : Type*} {f : α → β} {s t : Set α}

/-- A function constant on each of two sets that meet is constant on their union. -/
theorem IsConstOn.union (hs : IsConstOn f s) (ht : IsConstOn f t) (hst : (s ∩ t).Nonempty) :
    IsConstOn f (s ∪ t) := by
  obtain ⟨c, hcs, hct⟩ := hst
  have key : ∀ x ∈ s ∪ t, f x = f c := fun x hx ↦ hx.elim (hs · hcs) (ht · hct)
  exact .of_forall_eq (f c) key

/-- A function is constant on the union of two sets that meet exactly when it is constant on
each of them. -/
theorem isConstOn_union_iff (hst : (s ∩ t).Nonempty) :
    IsConstOn f (s ∪ t) ↔ IsConstOn f s ∧ IsConstOn f t :=
  ⟨fun h ↦ ⟨h.anti Set.subset_union_left, h.anti Set.subset_union_right⟩,
    fun h ↦ h.1.union h.2 hst⟩

end Function
