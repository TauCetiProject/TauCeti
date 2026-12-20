/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Algebra.BigOperators.Group.List
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Data.Finsupp.Order

/-!
# Endpoint differences along a list

The squared difference between the endpoints is bounded by the number of transitions times
the sum of their squared differences. Repeated transitions are counted with multiplicity.

The lemmas `List.sum_mul_sub_sq_le_finsupp_sum_length_consecutivePairs_mul_sum` and
`List.sub_sq_le_finsupp_sum_length_consecutivePairs_mul_sum` give the corresponding averaged
bounds for nonnegative finitely supported path weights of arbitrary or unit total mass.
-/

public section

namespace List

variable {α R : Type*}

/-- The squared difference of `f` between the endpoints of a nonempty list is at most the number
of consecutive pairs times the sum of the squared increments of `f` along them, with repeated
pairs counted with multiplicity. -/
theorem sub_sq_le_length_consecutivePairs_mul_sum
    [Ring R] [LinearOrder R] [IsStrictOrderedRing R] (f : α → R) {l : List α} {a b : α}
    (ha : l.head? = some a) (hb : l.getLast? = some b) :
    (f b - f a) ^ 2 ≤ (l.consecutivePairs.length : R) *
      (l.consecutivePairs.map (fun e => (f e.2 - f e.1) ^ 2)).sum := by
  have hsum := sum_consecutivePairs_sub_eq_sub f ha hb
  simpa [hsum, Function.comp_def] using
    Multiset.sq_sum_le_card_mul_sum_sq
      (↑(l.consecutivePairs.map (fun e => f e.2 - f e.1)) : Multiset R)

/-- If every supported list joins the same endpoints, nonnegative finitely supported weights
bound their total mass times the squared endpoint difference by the sum of each weight times
the number of transitions times the sum of squared increments along its list. -/
theorem sum_mul_sub_sq_le_finsupp_sum_length_consecutivePairs_mul_sum
    [Ring R] [LinearOrder R] [IsStrictOrderedRing R] {ν : List α →₀ R}
    (f : α → R) {a b : α}
    (hpaths : ∀ l ∈ ν.support, l.head? = some a ∧ l.getLast? = some b ∧ 0 ≤ ν l) :
    ν.sum (fun _ r => r) * (f b - f a) ^ 2 ≤
      ν.sum (fun l r => r * (l.consecutivePairs.length : R) *
        (l.consecutivePairs.map (fun e => (f e.2 - f e.1) ^ 2)).sum) := by
  classical
  rw [Finsupp.sum_mul]
  exact Finsupp.sum_le_sum fun l hl => by
    obtain ⟨hfirst, hlast, hr⟩ := hpaths l hl
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
      (sub_sq_le_length_consecutivePairs_mul_sum f hfirst hlast) hr

/-- For nonnegative finitely supported weights of total mass one, with every supported list
joining the same endpoints, the squared endpoint difference is bounded by the sum of each
weight times the number of transitions times the sum of squared increments along its list. -/
theorem sub_sq_le_finsupp_sum_length_consecutivePairs_mul_sum
    [Ring R] [LinearOrder R] [IsStrictOrderedRing R] {ν : List α →₀ R}
    (f : α → R) {a b : α}
    (hpaths : ∀ l ∈ ν.support, l.head? = some a ∧ l.getLast? = some b ∧ 0 ≤ ν l)
    (hmass : ν.sum (fun _ r => r) = 1) :
    (f b - f a) ^ 2 ≤ ν.sum (fun l r => r * (l.consecutivePairs.length : R) *
      (l.consecutivePairs.map (fun e => (f e.2 - f e.1) ^ 2)).sum) := by
  simpa only [hmass, one_mul] using
    sum_mul_sub_sq_le_finsupp_sum_length_consecutivePairs_mul_sum f hpaths

end List
