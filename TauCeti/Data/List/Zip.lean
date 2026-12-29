/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.List.Defs
public import Mathlib.Data.List.Zip
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Map2

/-!
# Zipping lists

The entries of zipping a binary function `f` over consecutive entries of a list, closed up by an
extra entry `b`, are described by `List.getElem_zipWith_tail_append_singleton`. If consecutive
entries are related by `R`, then a property that `R` implies for a function of two entries holds
for all values of that function on consecutive entries
(`List.IsChain.forall_mem_zipWith_tail_append_singleton`).

The equation `List.consecutivePairs_cons_cons` splits the first pair from the consecutive pairs of
the tail, and `List.consecutivePairs_scanl_cons` does the same for the successive values of a left
fold.

Let `g : α → β → M` take values in a commutative monoid and satisfy the exchange relation
`g a b * g a' b' = g a b' * g a' b`. Then the product of the `g aₖ bₖ` along two lists of the same
length depends on each list only up to permutation: it does not matter how the entries of the two
lists are paired (`List.prod_zipWith_eq_of_perm_right`, `List.prod_zipWith_eq_of_perm_left`, and
additively `List.sum_zipWith_eq_of_perm_right`, `List.sum_zipWith_eq_of_perm_left`).
-/

public section

namespace List

/-- Splitting off the first pair leaves the consecutive pairs of the tail. -/
theorem consecutivePairs_cons_cons {α : Type*} (a b : α) (l : List α) :
    (a :: b :: l).consecutivePairs = (a, b) :: (b :: l).consecutivePairs := rfl

/-- The consecutive pairs of the successive values of a left fold begin with its first step. -/
theorem consecutivePairs_scanl_cons {α β : Type*} (f : β → α → β) (b : β) (a : α) (l : List α) :
    ((a :: l).scanl f b).consecutivePairs =
      (b, f b a) :: (l.scanl f (f b a)).consecutivePairs := by
  cases l <;> simp [consecutivePairs_cons_cons]

/-- The entry at `i` of zipping `f` over the tail of `l`, closed up by `b`, and `l` itself applies
`f` to the next entry of `l` (or `b` at the last index) and `l[i]`. -/
theorem getElem_zipWith_tail_append_singleton {α β : Type*} (f : α → α → β) {b : α} {l : List α}
    {i : ℕ} (hi : i < (zipWith f (l.tail ++ [b]) l).length) :
    (zipWith f (l.tail ++ [b]) l)[i] =
      f (if h : i + 1 < l.length then l[i + 1] else b) (l[i]'(by simp at hi; omega)) := by
  rw [getElem_zipWith]
  split_ifs with h
  · rw [getElem_append_left (by simp; omega), getElem_tail]
  · rw [getElem_append_right (by simp; omega), getElem_singleton]

/-- If consecutive entries of `l`, closed up by `b`, are related by `R`, and `R x y` implies
`P (f y x)`, then `P` holds for the values of `f` at each entry's successor and the entry itself. -/
theorem IsChain.forall_mem_zipWith_tail_append_singleton {α β : Type*} {R : α → α → Prop}
    {P : β → Prop} {f : α → α → β} {b : α} {l : List α} (hl : (l ++ [b]).IsChain R)
    (hP : ∀ x y, R x y → P (f y x)) : ∀ c ∈ zipWith f (l.tail ++ [b]) l, P c := by
  induction l with
  | nil => simp
  | cons a l ih => cases l <;> simp_all

/-! ### Products along two lists and permutations -/

variable {α β M : Type*} [CommMonoid M] {g : α → β → M}

/-- If `g a b * g a' b' = g a b' * g a' b`, then the product of the `g aₖ bₖ` along two lists of the
same length does not change when the second list is permuted. -/
@[to_additive /-- If `g a b + g a' b' = g a b' + g a' b`, then the sum of the `g aₖ bₖ` along two
lists of the same length does not change when the second list is permuted. -/]
theorem prod_zipWith_eq_of_perm_right (hg : ∀ a a' b b', g a b * g a' b' = g a b' * g a' b)
    {l₁ l₂ : List β} (h : l₁.Perm l₂) (l : List α) (hl : l.length = l₁.length) :
    (zipWith g l l₁).prod = (zipWith g l l₂).prod := by
  induction h generalizing l with
  | nil => rfl
  | cons x _ ih =>
    obtain _ | ⟨a, l⟩ := l
    · simp at hl
    · rw [zipWith_cons_cons, zipWith_cons_cons, prod_cons, prod_cons, ih l (by simpa using hl)]
  | swap x y t =>
    obtain _ | ⟨a, _ | ⟨b, l⟩⟩ := l
    · simp at hl
    · simp at hl
    · simp only [zipWith_cons_cons, prod_cons, ← mul_assoc]
      rw [hg]
  | trans h _ ih ih' => rw [ih l hl, ih' l (hl.trans h.length_eq)]

/-- If `g a b * g a' b' = g a b' * g a' b`, then the product of the `g aₖ bₖ` along two lists of the
same length does not change when the first list is permuted. -/
@[to_additive /-- If `g a b + g a' b' = g a b' + g a' b`, then the sum of the `g aₖ bₖ` along two
lists of the same length does not change when the first list is permuted. -/]
theorem prod_zipWith_eq_of_perm_left (hg : ∀ a a' b b', g a b * g a' b' = g a b' * g a' b)
    {l₁ l₂ : List α} (h : l₁.Perm l₂) (l : List β) (hl : l₁.length = l.length) :
    (zipWith g l₁ l).prod = (zipWith g l₂ l).prod := by
  rw [← zipWith_flip, ← zipWith_flip g l₂]
  refine prod_zipWith_eq_of_perm_right (fun b b' a a' ↦ ?_) h l hl.symm
  rw [flip, flip, flip, flip, mul_comm, hg, mul_comm]

end List
