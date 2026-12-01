/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Minimal
public import Mathlib.Order.UpperLower.Basic
public import Mathlib.Order.UpperLower.CompleteLattice
public import Mathlib.Order.UpperLower.Principal

/-!
# Upper sets, lower sets, minimal elements, and pseudocomplements

In a preorder with well-founded `<`, every element of an upper set `D` lies above some minimal
element of `D`, so `D` is the union of the upper cones `Set.Ici a` over its minimal elements.

The lower sets of a preorder form a frame, so each lower set `s` has a Heyting complement
(pseudocomplement) `sᶜ`, the largest lower set disjoint from `s`. It consists of the elements none
of whose lower bounds lie in `s`. It differs from the set-theoretic complement `LowerSet.compl s`,
which is an upper set.

## Main results

* `IsUpperSet.biUnion_Ici_minimal`: an upper set in a preorder with `WellFoundedLT` equals
  `⋃ a ∈ {a | Minimal (· ∈ D) a}, Set.Ici a`.
* `LowerSet.mem_compl_iff_forall_le_notMem`: `a ∈ sᶜ` if and only if no `b ≤ a` lies in `s`.
* `LowerSet.mem_compl_compl_iff_forall_le_exists_le_mem`: `a ∈ sᶜᶜ` if and only if every
  `b ≤ a` lies above an element of `s`.
-/

public section

namespace IsUpperSet

/-- An upward-closed set `D` in a preorder with well-founded `<` is the union of the cones
`Set.Ici a` over its minimal elements `{a | Minimal (· ∈ D) a}`. -/
theorem biUnion_Ici_minimal {α : Type*} [Preorder α] [WellFoundedLT α]
    {D : Set α} (hD : IsUpperSet D) : ⋃ a ∈ {a | Minimal (· ∈ D) a}, Set.Ici a = D := by
  ext c
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_Ici, exists_prop]
  exact ⟨fun ⟨_, hmin, hle⟩ ↦ hD hle hmin.prop,
    fun hc ↦ let ⟨a, hle, hmin⟩ := exists_minimal_le_of_wellFoundedLT (· ∈ D) c hc; ⟨a, hmin, hle⟩⟩

end IsUpperSet

namespace LowerSet

variable {α : Type*} [Preorder α] {s : LowerSet α} {a : α}

/-- The Heyting complement (pseudocomplement) of a lower set `s` consists of the elements none of
whose lower bounds lie in `s`. -/
theorem mem_compl_iff_forall_le_notMem : a ∈ sᶜ ↔ ∀ b ≤ a, b ∉ s := by
  rw [← Iic_le, le_compl_iff_disjoint_right, disjoint_iff_inf_le]
  refine ⟨fun h b hb hbs ↦ h ⟨hb, hbs⟩, fun h b hb ↦ (h b hb.1 hb.2).elim⟩

/-- The double pseudocomplement of a lower set `s` consists of the elements each of whose lower
bounds lies above some element of `s`. -/
theorem mem_compl_compl_iff_forall_le_exists_le_mem : a ∈ sᶜᶜ ↔ ∀ b ≤ a, ∃ c ≤ b, c ∈ s := by
  simp only [mem_compl_iff_forall_le_notMem, not_forall, not_not, exists_prop]

end LowerSet
