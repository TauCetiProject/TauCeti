/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.Zip

/-!
# Differences of consecutive entries of a list

The entries of the differences of consecutive entries of a list, closed up by an extra entry `b`,
are described by `List.getElem_zipWith_sub_tail_append_singleton`. If consecutive entries are
related by `R`, then a property that `R` implies for a function of two entries holds for all values
of that function on consecutive entries (`List.IsChain.forall_mem_zipWith_tail_append_singleton`).

The equation `List.consecutivePairs_cons_cons` splits the first pair from the consecutive pairs of
the tail.
-/

public section

namespace List

/-- Splitting off the first pair leaves the consecutive pairs of the tail. -/
theorem consecutivePairs_cons_cons {α : Type*} (a b : α) (l : List α) :
    (a :: b :: l).consecutivePairs = (a, b) :: (b :: l).consecutivePairs := rfl

/-- The entry at `i` of the differences of consecutive entries of `l`, closed up by `b`, is the
difference from `l[i]` to the next entry of `l`, or to `b` at the last index. -/
theorem getElem_zipWith_sub_tail_append_singleton {G : Type*} [Sub G] {b : G} {l : List G}
    {i : ℕ} (hi : i < (zipWith (· - ·) (l.tail ++ [b]) l).length) :
    (zipWith (· - ·) (l.tail ++ [b]) l)[i] =
      (if h : i + 1 < l.length then l[i + 1] else b) - l[i]'(by simp at hi; omega) := by
  rw [getElem_zipWith]
  split_ifs with h
  · rw [getElem_append_left (by simp; omega), getElem_tail]
  · rw [getElem_append_right (by simp; omega)]
    simp

/-- If consecutive entries of `l`, closed up by `b`, are related by `R`, and `R x y` implies
`P (f y x)`, then `P` holds for the values of `f` at each entry's successor and the entry itself. -/
theorem IsChain.forall_mem_zipWith_tail_append_singleton {α β : Type*} {R : α → α → Prop}
    {P : β → Prop} {f : α → α → β} {b : α} {l : List α} (hl : (l ++ [b]).IsChain R)
    (hP : ∀ x y, R x y → P (f y x)) : ∀ c ∈ zipWith f (l.tail ++ [b]) l, P c := by
  induction l with
  | nil => simp
  | cons a l ih => cases l <;> simp_all

end List
