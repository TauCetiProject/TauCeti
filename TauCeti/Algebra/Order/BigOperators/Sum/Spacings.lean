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

More generally, for positive levels in a linearly ordered additive monoid with
`ExistsAddOfLE`, the widths can be chosen to recover every level by partial sums
(`Finset.exists_pos_sum_ite_le_eq`).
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

open Function in
/-- A finite set of positive levels admits positive widths whose partial sums are the levels.
Each width measures the gap from the preceding level, starting at zero. -/
theorem exists_pos_sum_ite_le_eq {R : Type*} [AddCommMonoid R] [LinearOrder R]
    [IsOrderedAddMonoid R] [ExistsAddOfLE R] (s : Finset R) (hs : ∀ t ∈ s, 0 < t) :
    ∃ b : R → R, (∀ t ∈ s, 0 < b t) ∧ ∀ t ∈ s, (∑ u ∈ s, if u ≤ t then b u else 0) = t := by
  classical
  induction s using induction_on_max with
  | empty => exact ⟨0, by simp⟩
  | insert a s hmax ih =>
    obtain ⟨b, hb, he⟩ := ih fun t ht ↦ hs t (mem_insert_of_mem ht)
    have hlt : ∑ u ∈ s, b u < a := by
      rcases s.eq_empty_or_nonempty with rfl | hn
      · simpa using hs a (mem_insert_self ..)
      have hm := s.max'_mem hn
      have hsum := he _ hm
      rw [sum_congr rfl (g := b) (fun u hu ↦ ite_eq_left (s.le_max' u hu))] at hsum
      exact hsum.trans_lt (hmax _ hm)
    obtain ⟨v, hv, hgap⟩ := exists_pos_add_of_lt' hlt
    have hne : ∀ t ∈ s, t ≠ a := fun t ht ↦ (hmax t ht).ne
    refine ⟨update b a v, ?_, ?_⟩
    · intro t ht
      rcases mem_insert.1 ht with rfl | ht
      · simpa using hv
      · simpa [hne t ht] using hb t ht
    intro t ht
    rw [sum_insert (fun ha ↦ hne a ha rfl)]
    rcases mem_insert.1 ht with rfl | ht
    · rw [ite_eq_left le_rfl, update_self, add_comm]
      apply Eq.trans _ hgap
      refine congrArg (· + v) (sum_congr rfl fun u hu ↦ ?_)
      simp [(hmax u hu).le, hne u hu]
    · rw [ite_eq_right (hmax t ht).not_ge, zero_add]
      exact (sum_congr rfl fun u hu ↦ by rw [update_of_ne (hne u hu)]).trans (he t ht)

end Finset
