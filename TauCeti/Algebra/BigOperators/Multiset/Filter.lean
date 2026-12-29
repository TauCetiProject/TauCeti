/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
public import Mathlib.Data.Multiset.Filter
import TauCeti.Data.Multiset.Filter

/-!
# Multisets determined by a filter and their sum

In a torsion-free cancellative commutative monoid, the multiplicity of one element `a ≠ 0` of a
multiset can be read off from the other elements and the sum. This is a consequence of
`Multiset.filter_ne_add_replicate_count`, which splits off the copies of `a`.

## Main results

* `Multiset.eq_of_filter_ne_eq_of_sum_eq`: multisets with equal sums that agree apart from the
  copies of some `a ≠ 0` are equal, in a torsion-free cancellative commutative monoid.
-/

public section

namespace Multiset

/-- In a torsion-free cancellative commutative monoid, two multisets with the same sum that agree
after removing all copies of some `a ≠ 0` are equal. -/
theorem eq_of_filter_ne_eq_of_sum_eq {M : Type*} [AddCancelCommMonoid M] [IsAddTorsionFree M]
    [DecidableEq M] {s t : Multiset M} {a : M} (ha : a ≠ 0)
    (h : s.filter (· ≠ a) = t.filter (· ≠ a)) (hsum : s.sum = t.sum) : s = t := by
  rw [← filter_ne_add_replicate_count s a, ← filter_ne_add_replicate_count t a, h] at hsum ⊢
  simp only [sum_add, sum_replicate, add_right_inj] at hsum
  rw [IsAddTorsionFree.nsmul_left_injective ha hsum]

end Multiset
