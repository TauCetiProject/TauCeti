/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Order.Interval.Set.UnorderedInterval

/-!
# Nearest points in linearly ordered additive commutative groups

Two points at the same least distance from a point have no point of the set strictly
between them (`TauCeti.forall_notMem_uIoo_of_abs_sub_eq`).
-/

public section

namespace TauCeti

/-- Two points at the same least distance from `x` have no point of the set strictly between
them. -/
theorem forall_notMem_uIoo_of_abs_sub_eq {α : Type*} [AddCommGroup α] [LinearOrder α]
    [IsOrderedAddMonoid α] {S : Set α} {a b x : α}
    (ha : ∀ t ∈ S, |a - x| ≤ |t - x|) (heq : |b - x| = |a - x|) :
    ∀ z ∈ S, z ∉ Set.uIoo a b := by
  intro z hz hzab
  refine (ha z hz).not_gt ?_
  have closer {l r : α} (hl : |l - x| = |a - x|) (hr : |r - x| = |a - x|)
      (hzlr : z ∈ Set.Ioo l r) : |z - x| < |a - x| := by
    apply abs_sub_lt_iff.2
    constructor
    · exact (sub_lt_sub_right hzlr.2 x).trans_le ((le_abs_self _).trans_eq hr)
    · rw [← hl, abs_sub_comm l x]
      exact (sub_lt_sub_left hzlr.1 x).trans_le (le_abs_self _)
  rw [Set.uIoo_eq_union] at hzab
  exact hzab.elim (closer rfl heq) (closer heq rfl)

end TauCeti
