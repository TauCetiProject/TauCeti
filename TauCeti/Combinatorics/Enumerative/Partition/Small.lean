/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import TauCeti.Combinatorics.Enumerative.Partition.Basic

/-!
# The partitions of two, three, four and five

The decreasingly sorted parts of a partition of two, three, four or five belong to the explicit
lists below. These exhaustive classifications label the small symmetric-group representations by
their Young diagrams. The partitions of two, three and four are also listed as finsets
(`Nat.Partition.univ_two`, `Nat.Partition.univ_three`, `Nat.Partition.univ_four`).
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

/-- The partitions of two are `(2)` and `(1, 1)`. -/
theorem univ_two : (Finset.univ : Finset (Nat.Partition 2)) =
    {indiscrete 2, TauCeti.Nat.Partition.ones 2} := by
  symm
  rw [Finset.eq_univ_iff_forall]
  intro μ
  simp only [Finset.mem_insert, Finset.mem_singleton, Nat.Partition.ext_iff,
    indiscrete_parts two_ne_zero, TauCeti.Nat.Partition.ones_parts]
  rw [← Multiset.sort_eq μ.parts (· ≥ ·)]
  rcases μ.sort_parts_two with h | h <;> simp [h, Multiset.replicate_succ, ← Multiset.cons_coe]

/-- The three partitions of three, written with decreasing parts. -/
theorem sort_parts_three (μ : Nat.Partition 3) :
    μ.parts.sort (· ≥ ·) = [3] ∨ μ.parts.sort (· ≥ ·) = [2, 1] ∨
      μ.parts.sort (· ≥ ·) = [1, 1, 1] := by
  have hs := Multiset.pairwise_sort μ.parts (· ≥ ·)
  have hp : ∀ x ∈ μ.parts.sort (· ≥ ·), 0 < x := fun _ hx => μ.parts_pos (by simpa using hx)
  have hsum := μ.sum_sort_parts
  generalize μ.parts.sort (· ≥ ·) = w at hs hp hsum ⊢
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩
  all_goals simp_all
  all_goals omega

/-- The partitions of three are `(3)`, `(2, 1)` and `(1, 1, 1)`. -/
theorem univ_three : (Finset.univ : Finset (Nat.Partition 3)) =
    {indiscrete 3, TauCeti.Nat.Partition.singletonSecondRow 1,
      TauCeti.Nat.Partition.ones 3} := by
  symm
  rw [Finset.eq_univ_iff_forall]
  intro μ
  simp only [Finset.mem_insert, Finset.mem_singleton, Nat.Partition.ext_iff,
    indiscrete_parts three_ne_zero, TauCeti.Nat.Partition.singletonSecondRow_parts,
    TauCeti.Nat.Partition.ones_parts]
  rw [← Multiset.sort_eq μ.parts (· ≥ ·)]
  rcases μ.sort_parts_three with h | h | h <;>
    simp [h, Multiset.replicate_succ, ← Multiset.cons_coe]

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

/-- The partitions of four are `(4)`, `(3, 1)`, `(2, 2)`, `(2, 1, 1)` and `(1, 1, 1, 1)`. -/
theorem univ_four : (Finset.univ : Finset (Nat.Partition 4)) =
    {indiscrete 4, TauCeti.Nat.Partition.singletonSecondRow 2, ofSums 4 {2, 2} (by simp),
      ofSums 4 {2, 1, 1} (by simp), TauCeti.Nat.Partition.ones 4} := by
  symm
  rw [Finset.eq_univ_iff_forall]
  intro μ
  simp only [Finset.mem_insert, Finset.mem_singleton, Nat.Partition.ext_iff,
    indiscrete_parts four_ne_zero, TauCeti.Nat.Partition.singletonSecondRow_parts,
    TauCeti.Nat.Partition.ones_parts]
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
