/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Partition.Basic

/-!
# The partitions of two, four and five

The decreasingly sorted parts of a partition of two, four or five belong to the explicit lists
below. These exhaustive classifications label the small symmetric-group representations by
their Young diagrams. For two and four the partitions are also listed as the elements of
`Finset.univ`, to evaluate sums over them.
-/

public section

namespace Nat.Partition

/-- The two partitions of two, written with decreasing parts. -/
theorem sort_parts_two (μ : Nat.Partition 2) :
    μ.parts.sort (· ≥ ·) = [2] ∨ μ.parts.sort (· ≥ ·) = [1, 1] := by
  have hs := Multiset.pairwise_sort μ.parts (· ≥ ·)
  have hp : ∀ x ∈ μ.parts.sort (· ≥ ·), 0 < x := fun _ hx => μ.parts_pos (by simpa using hx)
  have hsum : (μ.parts.sort (· ≥ ·)).sum = 2 := by
    rw [← Multiset.sum_coe, Multiset.sort_eq, μ.parts_sum]
  generalize μ.parts.sort (· ≥ ·) = w at hs hp hsum ⊢
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩
  all_goals simp_all
  all_goals omega

open Finset in
/-- The two partitions of two are `(2)` and `(1, 1)`. -/
theorem univ_two :
    (univ : Finset (Nat.Partition 2)) = {.indiscrete 2, TauCeti.Nat.Partition.ones 2} := by
  refine (eq_univ_of_forall fun μ => ?_).symm
  simp only [mem_insert, mem_singleton, Nat.Partition.ext_iff,
    TauCeti.Nat.Partition.ones_parts, indiscrete_parts two_ne_zero]
  rw [← Multiset.sort_eq μ.parts (· ≥ ·)]
  rcases μ.sort_parts_two with h | h <;> rw [h] <;> decide

/-- The five partitions of four, written with decreasing parts. -/
theorem sort_parts_four (μ : Nat.Partition 4) :
    μ.parts.sort (· ≥ ·) = [4] ∨ μ.parts.sort (· ≥ ·) = [3, 1] ∨
      μ.parts.sort (· ≥ ·) = [2, 2] ∨ μ.parts.sort (· ≥ ·) = [2, 1, 1] ∨
      μ.parts.sort (· ≥ ·) = [1, 1, 1, 1] := by
  have hs := Multiset.pairwise_sort μ.parts (· ≥ ·)
  have hp : ∀ x ∈ μ.parts.sort (· ≥ ·), 0 < x := fun _ hx => μ.parts_pos (by simpa using hx)
  have hsum : (μ.parts.sort (· ≥ ·)).sum = 4 := by
    rw [← Multiset.sum_coe, Multiset.sort_eq, μ.parts_sum]
  generalize μ.parts.sort (· ≥ ·) = w at hs hp hsum ⊢
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, t⟩⟩⟩⟩⟩
  all_goals simp_all
  all_goals omega

open Finset in
/-- The five partitions of four are `(4)`, `(3, 1)`, `(2, 2)`, `(2, 1, 1)` and `(1, 1, 1, 1)`. -/
theorem univ_four :
    (univ : Finset (Nat.Partition 4)) =
      {.indiscrete 4, TauCeti.Nat.Partition.singletonSecondRow 2, ⟨{2, 2}, by simp, by simp⟩,
        ⟨{2, 1, 1}, by simp, by simp⟩, TauCeti.Nat.Partition.ones 4} := by
  refine (eq_univ_of_forall fun μ => ?_).symm
  simp only [mem_insert, mem_singleton, Nat.Partition.ext_iff,
    TauCeti.Nat.Partition.singletonSecondRow_parts, TauCeti.Nat.Partition.ones_parts,
    indiscrete_parts four_ne_zero]
  rw [← Multiset.sort_eq μ.parts (· ≥ ·)]
  rcases μ.sort_parts_four with h | h | h | h | h <;> rw [h] <;> decide

/-- The seven partitions of five, written with decreasing parts. -/
theorem sort_parts_five (μ : Nat.Partition 5) :
    μ.parts.sort (· ≥ ·) = [5] ∨ μ.parts.sort (· ≥ ·) = [4, 1] ∨
      μ.parts.sort (· ≥ ·) = [3, 2] ∨ μ.parts.sort (· ≥ ·) = [3, 1, 1] ∨
      μ.parts.sort (· ≥ ·) = [2, 2, 1] ∨ μ.parts.sort (· ≥ ·) = [2, 1, 1, 1] ∨
      μ.parts.sort (· ≥ ·) = [1, 1, 1, 1, 1] := by
  have hs := Multiset.pairwise_sort μ.parts (· ≥ ·)
  have hp : ∀ x ∈ μ.parts.sort (· ≥ ·), 0 < x := fun _ hx => μ.parts_pos (by simpa using hx)
  have hsum : (μ.parts.sort (· ≥ ·)).sum = 5 := by
    rw [← Multiset.sum_coe, Multiset.sort_eq, μ.parts_sum]
  generalize μ.parts.sort (· ≥ ·) = w at hs hp hsum ⊢
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, t⟩⟩⟩⟩⟩⟩
  all_goals simp_all
  all_goals omega

end Nat.Partition
