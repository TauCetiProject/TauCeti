/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Order.Defs.LinearOrder
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring

/-!
# Lagrange's identity

For two finite families `f` and `g` in a commutative ring, the Gram determinant
`(∑ i, f i ^ 2) * (∑ i, g i ^ 2) - (∑ i, f i * g i) ^ 2` is the sum of the squares of the `2 × 2`
minors `f i * g j - f j * g i`, `i < j`, of the matrix with rows `f` and `g`. Over an ordered ring
this gives the Cauchy–Schwarz inequality `Finset.sum_mul_sq_le_sq_mul_sq` with its exact deficit.

## Main results

* `Finset.sum_sq_mul_sum_sq_sub_sq_sum_mul`: Lagrange's identity, for a finite set of indices in a
  linear order.
-/

public section

namespace Finset

/-- **Lagrange's identity**: the Gram determinant of two finite families in a commutative ring is
the sum of the squares of their `2 × 2` minors. -/
theorem sum_sq_mul_sum_sq_sub_sq_sum_mul {ι R : Type*} [LinearOrder ι] [CommRing R] (s : Finset ι)
    (f g : ι → R) :
    (∑ i ∈ s, f i ^ 2) * (∑ i ∈ s, g i ^ 2) - (∑ i ∈ s, f i * g i) ^ 2 =
      ∑ j ∈ s, ∑ i ∈ s with i < j, (f i * g j - f j * g i) ^ 2 := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s has ih =>
    have ha : a ∉ s := fun h ↦ lt_irrefl a (has a h)
    -- The pairs inside `s` are unchanged, and the new pairs are `(i, a)` for `i ∈ s`.
    have hs : ∑ j ∈ s, ∑ i ∈ insert a s with i < j, (f i * g j - f j * g i) ^ 2 =
        ∑ j ∈ s, ∑ i ∈ s with i < j, (f i * g j - f j * g i) ^ 2 :=
      sum_congr rfl fun j hj ↦ by rw [filter_insert, ite_eq_right (has j hj).not_gt]
    have hnew : ∑ i ∈ s, (f i * g a - f a * g i) ^ 2 =
        (∑ i ∈ s, f i ^ 2) * g a ^ 2 - 2 * (∑ i ∈ s, f i * g i) * (f a * g a) +
          (∑ i ∈ s, g i ^ 2) * f a ^ 2 := by
      simp only [sum_mul, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun i _ ↦ by ring
    rw [sum_insert ha (f := fun j ↦ ∑ i ∈ insert a s with i < j, _), hs, ← ih, filter_insert,
      ite_eq_right (lt_irrefl a), filter_true_of_mem has, hnew]
    simp only [sum_insert ha]
    ring

end Finset
