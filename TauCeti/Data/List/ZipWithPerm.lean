/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.List.Defs
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Map2

/-!
# Products along two lists and permutations

Let `g : α → β → M` take values in a commutative monoid and satisfy the exchange relation
`g a b * g a' b' = g a b' * g a' b`. Then the product of the `g aₖ bₖ` along two lists of the same
length depends on each list only up to permutation: it does not matter how the entries of the two
lists are paired.

## Main results

* `List.prod_zipWith_eq_of_perm_right`, `List.sum_zipWith_eq_of_perm_right`: permuting the second
  list does not change the product (the sum).
* `List.prod_zipWith_eq_of_perm_left`, `List.sum_zipWith_eq_of_perm_left`: permuting the first list
  does not change the product (the sum).
-/

public section

namespace List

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
