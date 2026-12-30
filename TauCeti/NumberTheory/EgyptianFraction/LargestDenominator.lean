/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Sort
import TauCeti.NumberTheory.EgyptianFraction.DenominatorBound
import TauCeti.NumberTheory.EgyptianFraction.OrderedResidual
import TauCeti.NumberTheory.EgyptianFraction.PrefixIntegrality

/-!
# The largest denominator in a unit-fraction representation of one

If `1 = 1 / d₁ + ⋯ + 1 / dₙ` with natural denominators, then every `dᵢ` is at most
`n ^ 2 ^ (n - 1)`. Order the denominators `d₁ ≤ ⋯ ≤ dₙ`. After the first `j - 1` terms, the
remaining sum is a positive rational with denominator dividing `d₁ ⋯ d_(j-1)`, so it is at least
`1 / (d₁ ⋯ d_(j-1))`. It is also at most `(n - j + 1) / d_j`. Hence
`d_j ≤ n · d₁ ⋯ d_(j-1)`, and induction gives the doubly exponential bound.

This is the arithmetic half of Landau's theorem that a finite group with `n` conjugacy classes
has order at most `n ^ 2 ^ (n - 1)`: by the class equation, the reciprocals of the centralizer
orders of the class representatives sum to one.

Zero denominators contribute `1 / 0 = 0` to the sum, so they need not be excluded, and the
denominators need not be listed in order.

## Main statements

* `Multiset.le_card_pow_two_pow_sub_one_of_sum_one_div_eq_one`: every member of a multiset of
  naturals whose reciprocals sum to one is at most `n ^ 2 ^ (n - 1)`, where `n` is the size of the
  multiset.
* `TauCeti.monotone_pow_two_pow_sub_one`: the bound `n ^ 2 ^ (n - 1)` is monotone in `n`.

## References

* E. Landau, *Über die Klassenzahl der binären quadratischen Formen von negativer Diskriminante*,
  Math. Ann. 56 (1903), 671–676.
-/

public section

open scoped BigOperators

namespace TauCeti

/-- The bound `n ^ 2 ^ (n - 1)` is monotone in `n`; its value at `0` is `0`. -/
theorem monotone_pow_two_pow_sub_one : Monotone fun n : ℕ ↦ n ^ 2 ^ (n - 1) := by
  intro a b hab
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  · exact (Nat.pow_le_pow_left hab _).trans
      (Nat.pow_le_pow_right (ha.trans_le hab) (Nat.pow_le_pow_right two_pos (by omega)))

/-- If `d` is monotone on the first `k` indices, `d 0` is positive, and the first `k`
reciprocals sum to one, then `d (k - 1) ≤ k ^ 2 ^ (k - 1)`. -/
private theorem le_pow_two_pow_of_sum_range_one_div_eq_one (d : ℕ → ℕ) {k : ℕ}
    (hmono : ∀ i j, i ≤ j → j < k → d i ≤ d j) (hpos : 0 < d 0)
    (hsum : ∑ i ∈ Finset.range k, (1 : ℚ) / d i = 1) :
    d (k - 1) ≤ k ^ 2 ^ (k - 1) := by
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp at hsum
    · exact hk
  have hd : ∀ i < k, 0 < d i := fun i hi ↦ hpos.trans_le (hmono 0 i (Nat.zero_le i) hi)
  refine denominator_le_pow_two_pow_of_residual k d (k - 1) (fun m hm ↦ ?_) (fun m hm ↦ ?_)
  · -- The residual after `m < k` terms clears to a positive natural number.
    obtain ⟨t, ht, heq⟩ := exists_pos_nat_eq_prod_mul_one_sub_sum_range_one_div (K := ℚ) d k m
      (fun i hi ↦ hd i (by omega)) (by omega) hsum.le
    rw [heq]
    exact_mod_cast ht
  · -- The residual after `m` terms is at most `(k - m) / d m ≤ k / d m`.
    calc 1 - ∑ i ∈ Finset.range m, (1 : ℚ) / d i ≤ ((k - m : ℕ) : ℚ) / d m :=
          one_sub_sum_range_one_div_le d k m
            (fun i hi ↦ hmono m i (Finset.mem_Ico.mp hi).1 (Finset.mem_Ico.mp hi).2)
            (hd m (by omega)) hsum
      _ ≤ (k : ℚ) / d m :=
          div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le k m) (Nat.cast_nonneg _)

/-- The bound for a multiset of positive naturals whose reciprocals sum to one. -/
private theorem le_card_pow_two_pow_sub_one_of_pos {s : Multiset ℕ} (hpos : ∀ d ∈ s, 0 < d)
    (hs : (s.map fun d : ℕ ↦ (1 : ℚ) / d).sum = 1) {d : ℕ} (hd : d ∈ s) :
    d ≤ Multiset.card s ^ 2 ^ (Multiset.card s - 1) := by
  set l := s.sort (· ≤ ·) with hl
  have hsorted : l.SortedLE := List.sortedLE_iff_pairwise.mpr (Multiset.pairwise_sort _ _)
  have hmem : ∀ {x}, x ∈ l ↔ x ∈ s := Multiset.mem_sort _
  have hlen : l.length = Multiset.card s := Multiset.length_sort _
  have hget : ∀ i (hi : i < l.length), l.getD i 0 = l[i] := fun i hi ↦ List.getD_eq_getElem _ _ hi
  have hle : ∀ i j (hi : i < l.length) (hj : j < l.length), i ≤ j → l[i] ≤ l[j] :=
    fun _ _ hi hj hij ↦ List.sortedLE_iff_getElem_le_getElem_of_le.mp hsorted hij
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (hmem.mpr hd)
  have hlast : l.getD (l.length - 1) 0 ≤ l.length ^ 2 ^ (l.length - 1) := by
    refine le_pow_two_pow_of_sum_range_one_div_eq_one (fun i ↦ l.getD i 0)
      (fun a b hab hb ↦ ?_) ?_ ?_
    · rw [hget a (hab.trans_lt hb), hget b hb]
      exact hle a b _ _ hab
    · rw [hget 0 (by omega)]
      exact hpos _ (hmem.mp (List.getElem_mem _))
    · rw [Finset.sum_range]
      calc ∑ a : Fin l.length, (1 : ℚ) / (l.getD a 0 : ℕ)
          = ∑ a : Fin l.length, (1 : ℚ) / (l[a.val] : ℕ) :=
            Finset.sum_congr rfl fun a _ ↦ by rw [hget a a.isLt]
        _ = (l.map fun d : ℕ ↦ (1 : ℚ) / d).sum :=
            Fin.sum_univ_fun_getElem l fun d : ℕ ↦ (1 : ℚ) / d
        _ = 1 := by rw [hl, ← Multiset.sum_coe, ← Multiset.map_coe, Multiset.sort_eq, hs]
  rw [hget _ (by omega)] at hlast
  calc l[i] ≤ l[l.length - 1] := hle i _ hi (by omega) (by omega)
    _ ≤ l.length ^ 2 ^ (l.length - 1) := hlast
    _ = Multiset.card s ^ 2 ^ (Multiset.card s - 1) := by rw [hlen]

end TauCeti

namespace Multiset

/-- **Largest denominator of a unit-fraction representation of one.** If the reciprocals of a
multiset `s` of naturals sum to one, then each member of `s` is at most `n ^ 2 ^ (n - 1)`, where
`n` is the number of members of `s`, counted with multiplicity. A member `0` contributes
`1 / 0 = 0` to the sum. -/
theorem le_card_pow_two_pow_sub_one_of_sum_one_div_eq_one (s : Multiset ℕ)
    (hs : (s.map fun d : ℕ ↦ (1 : ℚ) / d).sum = 1) {d : ℕ} (hd : d ∈ s) :
    d ≤ card s ^ 2 ^ (card s - 1) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd0
  · exact Nat.zero_le _
  -- Discard the zero members, which do not change the sum.
  have hfilter : ((s.filter (0 < ·)).map fun d : ℕ ↦ (1 : ℚ) / d).sum = 1 := by
    refine Eq.trans ?_ hs
    conv_rhs => rw [← filter_add_not (0 < ·) s]
    rw [map_add, sum_add, left_eq_add]
    refine sum_eq_zero fun x hx ↦ ?_
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
    simp [Nat.eq_zero_of_not_pos (mem_filter.mp hy).2]
  exact (TauCeti.le_card_pow_two_pow_sub_one_of_pos (fun x hx ↦ (mem_filter.mp hx).2) hfilter
    (mem_filter.mpr ⟨hd, hd0⟩)).trans
    (TauCeti.monotone_pow_two_pow_sub_one (card_le_card (filter_le _ s)))

end Multiset
