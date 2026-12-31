/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Sub.Unbundled.Basic

/-!
# Mapping functions over lists

Membership after mapping the second coordinate of a list of pairs can be witnessed by an
original pair with the same first coordinate.

If every entry is at least `c`, subtracting `c` and adding it back recovers the list for truncated
subtraction, in any type where `tsub_add_cancel_of_le` holds (`List.map_add_map_tsub`).
On `ℕ`, it is the list counterpart of `Nat.Partition.map_add_map_sub_parts` in
`TauCeti/Combinatorics/Enumerative/Partition/Basic.lean`.
-/

public section

namespace List

/-- Mapping the second coordinate preserves the first coordinate of each membership witness. -/
theorem mem_map_prodMap_id_iff {α β γ : Type*} (f : β → γ) (q : α × γ) (L : List (α × β)) :
    q ∈ L.map (Prod.map id f) ↔ ∃ b, (q.1, b) ∈ L ∧ f b = q.2 := by
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨a, b⟩, hb, rfl⟩
    exact ⟨b, hb, rfl⟩
  · rintro ⟨b, hb, h⟩
    exact ⟨(q.1, b), hb, Prod.ext rfl h⟩

/-- If every entry of a list is at least `c`, subtracting `c` from each entry and adding it back
recovers the list (truncated subtraction, as in `tsub_add_cancel_of_le`). -/
theorem map_add_map_tsub {α : Type*} [AddCommSemigroup α] [PartialOrder α] [ExistsAddOfLE α]
    [AddLeftMono α] [Sub α] [OrderedSub α] {l : List α} {c : α} (h : ∀ a ∈ l, c ≤ a) :
    (l.map (· - c)).map (· + c) = l := by
  rw [map_map]
  exact (map_congr_left fun a ha ↦ tsub_add_cancel_of_le (h a ha)).trans (map_id' l)

end List
