/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Data.Multiset.Defs
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Data.Finset.Card

/-!
# An interval of a geometric sequence avoiding a multiset

For `b ≥ 1`, the `n + 1` intervals `[bᵏ, bᵏ⁺¹)`, `k ≤ n`, are pairwise disjoint, so the values
`f a` of a multiset `s` of `n` points miss one of them
(`Multiset.exists_le_card_forall_notMem_Ico_pow`). With `f a = ‖z - a‖` this selects an annulus
`bᵏ ≤ ‖w - z‖ < bᵏ⁺¹` about `z` containing no point of `s`, which is how scales free of zeros are
chosen around a point in estimates for vortices.
-/

public section

namespace Multiset

/-- **An interval of a geometric sequence avoiding a multiset.** For `b ≥ 1`, one of the
`card s + 1` intervals `[bᵏ, bᵏ⁺¹)`, `k ≤ card s`, contains no value `f a`, `a ∈ s`. -/
theorem exists_le_card_forall_notMem_Ico_pow {α R : Type*} [Semiring R] [LinearOrder R]
    [IsOrderedRing R] (s : Multiset α) (f : α → R) {b : R} (hb : 1 ≤ b) :
    ∃ k ≤ card s, ∀ a ∈ s, f a ∉ Set.Ico (b ^ k) (b ^ (k + 1)) := by
  classical
  by_contra! h
  -- A value `t` lies in at most one interval.
  have hle {t : R} {j k : ℕ} (hj : b ^ j ≤ t) (hk : t < b ^ (k + 1)) : j ≤ k := by
    by_contra hjk
    exact (hj.trans_lt hk).not_ge (pow_le_pow_right₀ hb (by omega))
  -- Each of the `card s + 1` intervals contains a point of `s`; two of them share a point.
  have : Nonempty α := ⟨(h 0 (Nat.zero_le _)).choose⟩
  choose! a ha hka using h
  obtain ⟨j, hj, k, hk, hjk, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (card s + 1)) (t := s.toFinset)
    (by simpa [Nat.lt_succ_iff] using toFinset_card_le s)
    fun k hk ↦ mem_toFinset.2 (ha k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)))
  have hj' := hka j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
  have hk' := hka k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
  rw [heq] at hj'
  exact hjk (le_antisymm (hle hj'.1 hk'.2) (hle hk'.1 hj'.2))

end Multiset
