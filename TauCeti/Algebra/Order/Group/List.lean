/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.Unbundled.Basic
public import Mathlib.Data.List.Dedup
public import Mathlib.Data.List.Sort

/-!
# Gaps between consecutive entries of a list

In an ordered group, the quotients of consecutive entries of a strictly increasing list `l`,
closed up by a strict upper bound `b` of `l`, are all greater than `1`:
`List.one_lt_of_mem_zipWith_div_tail_append_singleton`, and additively the differences of
consecutive entries are positive, `List.pos_of_mem_zipWith_sub_tail_append_singleton`. For a
weakly increasing list and an upper bound `b` they are at least `1`, respectively nonnegative:
`List.one_le_of_mem_zipWith_div_tail_append_singleton` and
`List.nonneg_of_mem_zipWith_sub_tail_append_singleton`.

In a weakly increasing list, the zero differences of consecutive entries record its repetitions:
together with the distinct entries they number all entries, up to one more zero difference when
the closing entry `b` equals the last entry
(`List.count_zero_zipWith_sub_tail_append_singleton_add_length_dedup`). So there are at least
`l.length - l.dedup.length` zero differences, and exactly that many when every entry is below `b`.
-/

public section

namespace List

variable {G : Type*} [Group G] [Preorder G] [MulRightStrictMono G]

/-- The quotients of consecutive entries of a strictly increasing list `l`, closed up by a strict
upper bound `b` of `l`, are greater than `1`. -/
@[to_additive /-- The differences of consecutive entries of a strictly increasing list `l`, closed
up by a strict upper bound `b` of `l`, are positive. -/]
theorem one_lt_of_mem_zipWith_div_tail_append_singleton {b : G} {l : List G} (hl : l.SortedLT)
    (hb : ∀ x ∈ l, x < b) {g : G} (hg : g ∈ zipWith (· / ·) (l.tail ++ [b]) l) : 1 < g := by
  rw [sortedLT_iff_pairwise] at hl
  induction l with
  | nil => simp at hg
  | cons a l ih =>
    cases l with
    | nil =>
      obtain rfl : g = b / a := by simpa using hg
      exact one_lt_div'.2 (hb a mem_cons_self)
    | cons c l =>
      rw [tail_cons, cons_append, zipWith_cons_cons, mem_cons] at hg
      rcases hg with rfl | hg
      · exact one_lt_div'.2 (rel_of_pairwise_cons hl mem_cons_self)
      · exact ih hl.of_cons (fun x hx => hb x (mem_cons_of_mem _ hx)) (by simpa using hg)

section Monotone

variable {G : Type*} [Group G] [Preorder G] [MulRightMono G]

/-- The quotients of consecutive entries of a weakly increasing list `l`, closed up by an upper
bound `b` of `l`, are at least `1`. -/
@[to_additive /-- The differences of consecutive entries of a weakly increasing list `l`, closed
up by an upper bound `b` of `l`, are nonnegative. -/]
theorem one_le_of_mem_zipWith_div_tail_append_singleton {b : G} {l : List G} (hl : l.SortedLE)
    (hb : ∀ x ∈ l, x ≤ b) {g : G} (hg : g ∈ zipWith (· / ·) (l.tail ++ [b]) l) : 1 ≤ g := by
  rw [sortedLE_iff_pairwise] at hl
  induction l with
  | nil => simp at hg
  | cons a l ih =>
    cases l with
    | nil =>
      obtain rfl : g = b / a := by simpa using hg
      exact one_le_div'.2 (hb a mem_cons_self)
    | cons c l =>
      rw [tail_cons, cons_append, zipWith_cons_cons, mem_cons] at hg
      rcases hg with rfl | hg
      · exact one_le_div'.2 (rel_of_pairwise_cons hl mem_cons_self)
      · exact ih hl.of_cons (fun x hx => hb x (mem_cons_of_mem _ hx)) (by simpa using hg)

end Monotone

section Count

variable {G : Type*} [AddGroup G] [PartialOrder G] [DecidableEq G]

/-- In a weakly increasing list `l`, closed up by `b`, the zero differences of consecutive entries
and the distinct entries together number the entries, plus one if `b` is the last entry. -/
theorem count_zero_zipWith_sub_tail_append_singleton_add_length_dedup (b : G) {l : List G}
    (hl : l.SortedLE) :
    (zipWith (· - ·) (l.tail ++ [b]) l).count 0 + l.dedup.length =
      l.length + if l.getLast? = some b then 1 else 0 := by
  rw [sortedLE_iff_pairwise] at hl
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil =>
      by_cases hab : b = a
      · simp [hab]
      · simp [hab, Ne.symm hab, sub_eq_zero]
    | cons c l =>
      have ih := ih hl.of_cons
      have hac : a ≤ c := rel_of_pairwise_cons hl mem_cons_self
      rw [tail_cons] at ih
      rw [tail_cons, cons_append, zipWith_cons_cons, count_cons, getLast?_cons_cons,
        length_cons]
      rcases hac.eq_or_lt with rfl | hac
      · rw [dedup_cons_of_mem mem_cons_self]
        simp only [sub_self, BEq.rfl, ite_true]
        omega
      · have hnot : a ∉ c :: l := fun hmem ↦ by
          rcases mem_cons.mp hmem with h | h
          · exact hac.ne h
          · exact hac.not_ge (rel_of_pairwise_cons hl.of_cons h)
        rw [dedup_cons_of_notMem hnot, length_cons]
        simp only [beq_iff_eq, sub_eq_zero, hac.ne', ite_false]
        omega

/-- A weakly increasing list `l`, closed up by any `b`, has at least `l.length - l.dedup.length`
zero differences of consecutive entries, one for each repetition of an entry. -/
theorem length_sub_length_dedup_le_count_zero_zipWith_sub_tail_append_singleton (b : G)
    {l : List G} (hl : l.SortedLE) :
    l.length - l.dedup.length ≤ (zipWith (· - ·) (l.tail ++ [b]) l).count 0 := by
  have := count_zero_zipWith_sub_tail_append_singleton_add_length_dedup b hl
  split_ifs at this <;> omega

/-- A weakly increasing list `l`, closed up by a strict upper bound `b`, has exactly
`l.length - l.dedup.length` zero differences of consecutive entries. -/
theorem count_zero_zipWith_sub_tail_append_singleton {b : G} {l : List G} (hl : l.SortedLE)
    (hb : ∀ x ∈ l, x < b) :
    (zipWith (· - ·) (l.tail ++ [b]) l).count 0 = l.length - l.dedup.length := by
  have := count_zero_zipWith_sub_tail_append_singleton_add_length_dedup b hl
  have hlast : l.getLast? ≠ some b := fun h ↦ (hb b (mem_of_getLast? h)).false
  simp only [hlast, ite_false] at this
  omega

end Count

end List
