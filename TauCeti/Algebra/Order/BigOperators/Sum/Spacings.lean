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
public import TauCeti.Order.LeftStep

/-!
# Spacings of a finite set

A finite set in a canonically ordered additive monoid determines consecutive intervals
starting at zero. Their lengths telescope to the largest element, with the empty set
giving a total length of zero.

More generally, in a linear order with a bottom element, a sum over the points `d` of a finite set
of terms depending on `d` and on the previous point `s.leftStep d` is a sum over the consecutive
pairs of an increasing enumeration of the set (`Finset.sum_leftStep_eq_sum_range`).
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

/-- Let `u 0 < u 1 < ⋯ < u n` be the points of `insert ⊥ s`, and let `φ` be a function of two points
with `φ ⊥ ⊥ = 0`. The sum over `d ∈ s` of `φ` at the left step of `d` and at `d` is the sum of `φ`
over the consecutive points `u i` and `u (i + 1)`. -/
theorem sum_leftStep_eq_sum_range {ι M : Type*} [LinearOrder ι] [OrderBot ι] [AddCommMonoid M]
    {s : Finset ι} {u : ℕ → ι} {n : ℕ} (hu : StrictMonoOn u (Set.Iic n))
    (hus : u '' Set.Iic n = insert ⊥ (s : Set ι)) {φ : ι → ι → M} (hφ : φ ⊥ ⊥ = 0) :
    ∑ d ∈ s, φ (s.leftStep d) d = ∑ i ∈ range n, φ (u i) (u (i + 1)) := by
  have hu0 : u 0 = ⊥ := by
    obtain ⟨m, hm, h⟩ := hus.ge (Set.mem_insert ⊥ _)
    exact le_bot_iff.1 ((hu.monotoneOn n.zero_le hm m.zero_le).trans_eq h)
  have himg : insert ⊥ s = (range (n + 1)).image u := coe_injective <| by
    rw [coe_insert, ← hus, coe_image]
    congr 1
    ext i
    simp [Nat.lt_succ_iff]
  calc ∑ d ∈ s, φ (s.leftStep d) d
    _ = ∑ d ∈ insert ⊥ s, φ (s.leftStep d) d :=
      (sum_insert_of_eq_zero_if_notMem fun _ ↦ by rw [leftStep_bot, hφ]).symm
    _ = ∑ i ∈ range (n + 1), φ (s.leftStep (u i)) (u i) := by
      rw [himg, sum_image fun i hi j hj h ↦ hu.injOn (Nat.lt_succ_iff.1 (mem_range.1 hi))
        (Nat.lt_succ_iff.1 (mem_range.1 hj)) h]
    _ = ∑ i ∈ range n, φ (u i) (u (i + 1)) := by
      rw [sum_range_succ', hu0, leftStep_bot, hφ, add_zero]
      exact sum_congr rfl fun i hi ↦ by rw [leftStep_eq_of_strictMonoOn hu hus (mem_range.1 hi)]

end Finset
