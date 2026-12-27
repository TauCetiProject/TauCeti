/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Monoid.Canonical.Defs
public import Mathlib.Algebra.Order.Sub.Unbundled.Basic
public import Mathlib.Data.Finset.Max

/-!
# Spacings of a finite set

A finite set in a canonically ordered additive monoid determines consecutive intervals
starting at zero. Their lengths telescope to the largest element, with the empty set
giving a total length of zero.
-/

public section

namespace Finset

/-- Summing the gaps from each element of `s` to its strict predecessor, with zero as the
predecessor of the least element, gives the supremum of `s`. -/
theorem sum_tsub_sup_filter_lt {α : Type*} [AddCommMonoid α] [LinearOrder α] [OrderBot α]
    [CanonicallyOrderedAdd α] [Sub α] [OrderedSub α] (s : Finset α) :
    ∑ x ∈ s, (x - (s.filter (· < x)).sup id) = s.sup id := by
  induction s using induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have hle : s.sup id ≤ a := Finset.sup_le fun x hx ↦ (ha x hx).le
    have hlt : (insert a s).filter (· < a) = s := by
      simp [filter_insert, filter_true_of_mem ha]
    rw [sum_insert (fun h ↦ (ha a h).false), hlt, sup_insert, id_eq, sup_eq_left.mpr hle]
    refine (congrArg (a - s.sup id + ·) (Eq.trans ?_ ih)).trans (tsub_add_cancel_of_le hle)
    refine sum_congr rfl fun x hx ↦ ?_
    simp [filter_insert, not_lt.mpr (ha x hx).le]

end Finset
