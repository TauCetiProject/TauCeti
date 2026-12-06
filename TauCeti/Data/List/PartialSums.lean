/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Batteries.Data.List.Scan
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# Membership in the partial sums of a list

The partial sums `L.partialSums` of a list `L` in an additive monoid are the sums
`(L.take k).sum` of its prefixes (`List.mem_partialSums_iff`). Read as the block lengths of a
composition, they are the positions of the block boundaries. This file describes membership in
the partial sums of a cons, of an append, and of a list with its zero entries removed.

## Main results

* `List.mem_partialSums_iff`: the partial sums are exactly the sums of the prefixes.
* `List.mem_partialSums_cons` and `List.mem_partialSums_append`: membership in the partial sums
  of `a :: L` and of `L₁ ++ L₂`.
* `List.mem_partialSums_filter_bne_zero`: removing the zero entries does not change the set of
  partial sums.
-/

public section

namespace List

variable {M : Type*}

section AddMonoid

variable [AddMonoid M]

/-- The partial sums of a list are the sums of its prefixes. -/
theorem mem_partialSums_iff {L : List M} {s : M} :
    s ∈ L.partialSums ↔ ∃ k, (L.take k).sum = s := by
  rw [mem_iff_getElem]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k, (getElem_partialSums hk).symm⟩
  · rintro ⟨k, rfl⟩
    refine ⟨min k L.length, by simp, ?_⟩
    rw [getElem_partialSums, ← take_eq_take_min]

/-- The partial sums of `L₁ ++ L₂` are those of `L₁` and the sum of `L₁` plus those of `L₂`. -/
@[simp]
theorem mem_partialSums_append {L₁ L₂ : List M} {s : M} :
    s ∈ (L₁ ++ L₂).partialSums ↔ s ∈ L₁.partialSums ∨ ∃ t ∈ L₂.partialSums, s = L₁.sum + t := by
  simp only [mem_partialSums_iff]
  constructor
  · rintro ⟨k, rfl⟩
    rcases Nat.lt_or_ge L₁.length k with hk | hk
    · refine Or.inr ⟨_, ⟨k - L₁.length, rfl⟩, ?_⟩
      rw [take_append, take_of_length_le hk.le, sum_append]
    · exact Or.inl ⟨k, by rw [take_append_of_le_length hk]⟩
  · rintro (⟨k, rfl⟩ | ⟨t, ⟨k, rfl⟩, rfl⟩)
    · refine ⟨min k L₁.length, ?_⟩
      rw [take_append_of_le_length (min_le_right _ _), ← take_eq_take_min]
    · refine ⟨L₁.length + k, ?_⟩
      rw [take_append, take_of_length_le (by omega), sum_append, Nat.add_sub_cancel_left]

/-- The partial sums of `a :: L` are `0` and `a` plus those of `L`. -/
@[simp]
theorem mem_partialSums_cons {a : M} {L : List M} {s : M} :
    s ∈ (a :: L).partialSums ↔ s = 0 ∨ ∃ t ∈ L.partialSums, s = a + t := by
  simp only [partialSums_cons, mem_cons, mem_map]
  constructor
  · rintro (rfl | ⟨t, ht, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨t, ht, rfl⟩
  · rintro (rfl | ⟨t, ht, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨t, ht, rfl⟩

/-- `0` is a partial sum of every list. -/
@[simp]
theorem zero_mem_partialSums (L : List M) : 0 ∈ L.partialSums :=
  mem_partialSums_iff.mpr ⟨0, rfl⟩

/-- The sum of a list is one of its partial sums. -/
@[simp]
theorem sum_mem_partialSums (L : List M) : L.sum ∈ L.partialSums :=
  mem_partialSums_iff.mpr ⟨L.length, by rw [take_length]⟩

/-- The partial sums of `A ++ x :: B` are those of `A` and the sum of `A ++ [x]` plus those of
`B`. -/
theorem mem_partialSums_append_cons {A B : List M} {x s : M} :
    s ∈ (A ++ x :: B).partialSums ↔
      s ∈ A.partialSums ∨ ∃ t ∈ B.partialSums, s = A.sum + x + t := by
  rw [mem_partialSums_append]
  constructor
  · rintro (h | ⟨t, ht, rfl⟩)
    · exact Or.inl h
    · rcases mem_partialSums_cons.mp ht with rfl | ⟨t', ht', rfl⟩
      · exact Or.inl (by simp)
      · exact Or.inr ⟨t', ht', by rw [add_assoc]⟩
  · rintro (h | ⟨t, ht, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨x + t, mem_partialSums_cons.mpr (Or.inr ⟨t, ht, rfl⟩), by rw [add_assoc]⟩

/-- The partial sums of `A ++ x :: y :: B` are those of `A`, the sum of `A ++ [x]`, and the sum
of `A ++ [x, y]` plus those of `B`. -/
theorem mem_partialSums_append_cons_cons {A B : List M} {x y s : M} :
    s ∈ (A ++ x :: y :: B).partialSums ↔
      s ∈ A.partialSums ∨ s = A.sum + x ∨ ∃ t ∈ B.partialSums, s = A.sum + x + y + t := by
  rw [mem_partialSums_append_cons]
  constructor
  · rintro (h | ⟨t, ht, rfl⟩)
    · exact Or.inl h
    · rcases mem_partialSums_cons.mp ht with rfl | ⟨t', ht', rfl⟩
      · exact Or.inr (Or.inl (add_zero _))
      · exact Or.inr (Or.inr ⟨t', ht', by simp only [add_assoc]⟩)
  · rintro (h | rfl | ⟨t, ht, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨0, zero_mem_partialSums _, (add_zero _).symm⟩
    · exact Or.inr ⟨y + t, mem_partialSums_cons.mpr (Or.inr ⟨t, ht, rfl⟩), by rw [add_assoc]⟩

/-- Removing the zero entries of a list does not change its partial sums. -/
@[simp]
theorem mem_partialSums_filter_bne_zero [BEq M] [LawfulBEq M] (L : List M) (s : M) :
    s ∈ (L.filter (· != 0)).partialSums ↔ s ∈ L.partialSums := by
  induction L generalizing s with
  | nil => simp
  | cons a L ih =>
    by_cases ha : a = 0
    · subst ha
      rw [filter_cons_of_neg (by simp), ih, mem_partialSums_cons]
      constructor
      · exact fun h => Or.inr ⟨s, h, (zero_add s).symm⟩
      · rintro (rfl | ⟨t, h, rfl⟩)
        · exact zero_mem_partialSums L
        · rwa [zero_add]
    · rw [filter_cons_of_pos (by simpa using ha), mem_partialSums_cons, mem_partialSums_cons]
      simp only [ih]

end AddMonoid

/-- In a canonically ordered additive monoid, every partial sum of a list is at most its sum. -/
theorem le_sum_of_mem_partialSums [AddCommMonoid M] [PartialOrder M] [CanonicallyOrderedAdd M]
    {L : List M} {s : M} (h : s ∈ L.partialSums) : s ≤ L.sum := by
  obtain ⟨k, rfl⟩ := mem_partialSums_iff.mp h
  exact (take_sublist k L).sum_le_sum fun _ _ => zero_le

end List
