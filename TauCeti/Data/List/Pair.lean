/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Group.Nat.Even

/-!
# Grouping consecutive list elements into pairs

This file provides the elementary list operation that groups consecutive elements into disjoint
ordered pairs, dropping a possible final unpaired element.

## Main results

* `List.pairAdjacent` groups consecutive elements into pairs.
* `List.prod_map_pairAdjacent` recovers a mapped product from the pairs of an even-length list;
  `List.sum_map_pairAdjacent` is its additive version.
* `List.length_pairAdjacent` computes the number of pairs.
* `List.length_flatMap_pair` and `List.getElem_flatMap_pair` give the length and entries of
  flattening a list of pairs into `[p.1, p.2]`.
-/

public section

namespace List

variable {α β : Type*}

/-- Group consecutive elements into disjoint ordered pairs, dropping a final unpaired element. -/
def pairAdjacent : List α → List (α × α)
  | a :: b :: l => (a, b) :: pairAdjacent l
  | _ => []

/-- Multiplying the mapped entries of each consecutive pair recovers the mapped product of an
even-length list. The codomain need only be a semigroup with a `1`; no unit law is required. -/
@[to_additive /-- Adding the mapped entries of each consecutive pair recovers the mapped sum of an
even-length list. The codomain need only be an additive semigroup with a `0`; no unit law is
required. -/]
theorem prod_map_pairAdjacent [Semigroup β] [One β] (f : α → β) :
    ∀ (l : List α), Even l.length →
      ((pairAdjacent l).map fun p => f p.1 * f p.2).prod = (l.map f).prod
  | [], _ => by simp [pairAdjacent]
  | [_], hl => by simp at hl
  | a :: b :: l, hl => by
      simp [pairAdjacent, prod_map_pairAdjacent f l (by grind), mul_assoc]

/-- The number of consecutive pairs in a list is half its length, rounded down. -/
@[simp]
theorem length_pairAdjacent : ∀ (l : List α), (pairAdjacent l).length = l.length / 2
  | [] | [_] => by simp [pairAdjacent]
  | _ :: _ :: l => by simp [pairAdjacent, length_pairAdjacent l]; omega

/-- Flattening a list of pairs `C` into `[p.1, p.2]` produces a list of length `2 * C.length`. -/
theorem length_flatMap_pair (C : List (α × α)) :
    (C.flatMap fun p => [p.1, p.2]).length = 2 * C.length := by
  simp [List.length_flatMap, List.map_const', Nat.mul_comm]

/-- The entries at indices `2 * i` and `2 * i + 1` of `C.flatMap fun p => [p.1, p.2]` are the two
components of `C[i]`. -/
theorem getElem_flatMap_pair (C : List (α × α)) {i : ℕ} (hi : i < C.length) :
    (C.flatMap fun p => [p.1, p.2])[2 * i]'(by rw [length_flatMap_pair]; omega) = C[i].1 ∧
    (C.flatMap fun p => [p.1, p.2])[2 * i + 1]'(by rw [length_flatMap_pair]; omega) = C[i].2 := by
  induction C generalizing i with
  | nil => simp at hi
  | cons p C ih =>
    cases i with
    | zero => simp
    | succ i =>
      simpa [Nat.mul_succ, add_assoc] using ih (Nat.succ_lt_succ_iff.1 hi)

section PairProd

variable {α M : Type*} [Monoid M]

/-- The product of `c x y` over all pairs of positions in a list with `x` preceding `y`. -/
def pairProd (c : α → α → M) : List α → M
  | [] => 1
  | x :: xs => (xs.map (c x)).prod * pairProd c xs

@[simp] theorem pairProd_nil (c : α → α → M) : ([] : List α).pairProd c = 1 := (rfl)

@[simp] theorem pairProd_cons (c : α → α → M) (x : α) (xs : List α) :
    (x :: xs).pairProd c = (xs.map (c x)).prod * xs.pairProd c := (rfl)

/-- Permuting a list preserves its pair product for a symmetric function into a commutative
monoid. -/
theorem Perm.pairProd_eq {N : Type*} [CommMonoid N] {c : α → α → N} {xs ys : List α}
    (h : xs.Perm ys) (hc : ∀ x y, c x y = c y x) : xs.pairProd c = ys.pairProd c := by
  induction h with
  | nil => rfl
  | cons x h ih => rw [pairProd_cons, pairProd_cons, ih, (h.map (c x)).prod_eq]
  | swap x y xs => simp only [pairProd_cons, List.map_cons, List.prod_cons, hc y x]; ac_rfl
  | trans _ _ ih ih' => exact ih.trans ih'

end PairProd

end List
