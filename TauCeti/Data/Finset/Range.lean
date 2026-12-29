/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Order.UpperLower.Basic
import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Finset.Nat

/-!
# Initial segments of the natural numbers

A finite set closed under predecessors is a range (`Finset.eq_range_card_iff`); so is a finite
lower set of naturals (`Finset.mem_iff_lt_card_of_isLowerSet`).
Filtering `range h` by `c * s ≤ m` truncates the range at `m / c + 1` when `c > 0`.
Every finite set with `n` elements is listed without repetition by `range n`
(`Finset.exists_injOn_image_range_eq`).
The segment `range n` splits into two halves (`Finset.exists_disjoint_union_eq_range`).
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
    i ∈ S ↔ i < #S :=
  (Finset.ext_iff.1 ((eq_range_card_iff S).2 fun k hk ↦ hS (Nat.le_succ k) hk) i).trans mem_range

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

/-- A finite set of `n` elements is listed without repetition by the first `n` natural numbers. -/
theorem exists_injOn_image_range_eq {α : Type*} [DecidableEq α] [Nonempty α] {s : Finset α} {n : ℕ}
    (hs : #s = n) : ∃ v : ℕ → α, Set.InjOn v (range n) ∧ (range n).image v = s := by
  obtain ⟨v, hv⟩ := (range n).finite_toSet.exists_bijOn_of_encard_eq (t := (s : Set α))
    (by rw [Set.encard_coe_eq_coe_finsetCard, Set.encard_coe_eq_coe_finsetCard, card_range, hs])
  exact ⟨v, hv.injOn, by exact_mod_cast hv.image_eq⟩

/-- The first `n` natural numbers split into two disjoint sets, each with at least `(n - 1) / 2`
elements. -/
theorem exists_disjoint_union_eq_range (n : ℕ) :
    ∃ s t : Finset ℕ, Disjoint s t ∧ s ∪ t = range n ∧ #s + #t = n ∧
      n ≤ 2 * #s + 1 ∧ n ≤ 2 * #t + 1 := by
  have hs : #(range (n / 2)) = n / 2 := card_range _
  have ht : #(Ico (n / 2) n) = n - n / 2 := Nat.card_Ico _ _
  refine ⟨range (n / 2), Ico (n / 2) n, ?_, ?_, by omega, by omega, by omega⟩
  · simpa only [range_eq_Ico] using Ico_disjoint_Ico_consecutive 0 (n / 2) n
  · simpa only [range_eq_Ico] using
      Ico_union_Ico_eq_Ico (Nat.zero_le _) (Nat.div_le_self n 2)

end Finset
