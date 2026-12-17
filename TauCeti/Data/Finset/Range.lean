/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Order.UpperLower.Basic
import Mathlib.Order.Interval.Finset.Nat

/-!
# Initial segments of the natural numbers

A finite set closed under predecessors is a range (`Finset.eq_range_card_iff`); so is a finite
lower set of naturals (`Finset.mem_iff_lt_card_of_isLowerSet`).
Filtering `range h` by `c * s ≤ m` truncates the range at `m / c + 1` when `c > 0`.
-/

public section

namespace Finset

/-- A finite set of naturals is an initial segment exactly when it is closed under
predecessors of positive elements. -/
theorem eq_range_card_iff (s : Finset ℕ) :
    s = range s.card ↔ ∀ k, k + 1 ∈ s → k ∈ s := by
  constructor
  · intro hs k
    rw [hs, mem_range, mem_range]
    exact Nat.lt_of_succ_lt
  · intro hdown
    have hlower : IsLowerSet (s : Set ℕ) := fun _ _ hle hk ↦
      Nat.decreasingInduction (motive := fun t _ ↦ t ∈ s) (fun t _ ↦ hdown t) hk hle
    obtain ⟨n, hn⟩ := hlower.eq_univ_or_Iio.resolve_left
      ((Set.ne_univ_iff_exists_notMem _).mpr s.exists_notMem)
    have hs : s = range n := by
      rw [← Nat.Iio_eq_range, ← coe_inj, coe_Iio, hn]
    rw [hs, card_range]

/-- A finite set `S` of naturals closed under going down consists of the naturals below `#S`. -/
theorem mem_iff_lt_card_of_isLowerSet {S : Finset ℕ} (hS : IsLowerSet (S : Set ℕ)) {i : ℕ} :
    i ∈ S ↔ i < #S := by
  constructor
  · intro hi
    have h : range (i + 1) ⊆ S := fun k hk ↦ hS (Nat.lt_succ_iff.1 (mem_range.1 hk)) hi
    exact Nat.lt_of_succ_le (by simpa using card_le_card h)
  · intro hi
    by_contra hiS
    have h : S ⊆ range i := fun k hk ↦ mem_range.2 (lt_of_not_ge fun hik ↦ hiS (hS hik hk))
    have := card_le_card h
    rw [card_range] at this
    omega

/-- For `c > 0`, filtering `range h` by `c * s ≤ m` yields
`range (min h (m / c + 1))`. -/
theorem filter_range_mul_le {h c m : ℕ} (hc : 0 < c) :
    (range h).filter (fun s ↦ c * s ≤ m) = range (min h (m / c + 1)) := by
  ext s
  simp only [mem_filter, mem_range, lt_min_iff, Nat.lt_succ_iff,
    Nat.le_div_iff_mul_le hc, Nat.mul_comm c]

/-- If `m / c < h` and `c > 0`, filtering `range h` by `c * s ≤ m` yields
`range (m / c + 1)`. -/
theorem filter_range_mul_le_of_div_lt {h c m : ℕ} (hc : 0 < c) (hm : m / c < h) :
    (range h).filter (fun s ↦ c * s ≤ m) = range (m / c + 1) := by
  rw [filter_range_mul_le hc, min_eq_right hm]

end Finset
