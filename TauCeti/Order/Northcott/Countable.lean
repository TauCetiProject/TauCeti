/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Countable
public import Mathlib.Order.Cofinal
public import Mathlib.Order.Northcott

/-!
# Countability of the index type of a Northcott function

A Northcott function with values in an order that has a countable cofinal subset, such as `ℕ` or
`ℝ`, has a countable index type: the index type is the union of the finite sublevel sets over the
cofinal subset.
-/

public section

namespace Northcott

/-- The index type of a Northcott function is countable if the codomain has a countable cofinal
subset. -/
theorem countable_of_isCofinal {ι α : Type*} [LE α] (f : ι → α) [Northcott f] {s : Set α}
    (hs : IsCofinal s) (hsc : s.Countable) : Countable ι := by
  refine Set.countable_univ_iff.mp
    ((hsc.biUnion fun b _ ↦ (finite_le (h := f) b).countable).mono fun i _ ↦ ?_)
  obtain ⟨b, hb, hib⟩ := hs (f i)
  exact Set.mem_biUnion hb hib

/-- The index type of a Northcott function with values in a countable preorder is countable. -/
theorem countable {ι α : Type*} [Preorder α] [Countable α] (f : ι → α) [Northcott f] :
    Countable ι :=
  countable_of_isCofinal f IsCofinal.univ Set.countable_univ

end Northcott
