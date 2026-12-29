/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Conj.CentralizerOrders
import TauCeti.GroupTheory.ClassEquation
import TauCeti.NumberTheory.EgyptianFraction.LargestDenominator

/-!
# The order of a finite group is bounded by its number of conjugacy classes

**Landau's theorem**: a finite group with `k` conjugacy classes has order at most
`k ^ 2 ^ (k - 1)`. The class equation says that the reciprocals of the centralizer orders
`d₁ ≤ ⋯ ≤ d_k` of the class representatives sum to one, and the largest of them, the centralizer
of the identity, is the group order. The bound is then the unit-fraction bound
`Multiset.le_card_pow_two_pow_sub_one_of_sum_one_div_eq_one`.

Both bounds are stated for every group: an infinite group has `Nat.card G = 0`.

## Main statements

* `TauCeti.sum_map_one_div_centralizerOrders_eq_one`: the reciprocals of the sorted
  centralizer orders sum to one.
* `TauCeti.natCard_le_natCard_conjClasses_pow_two_pow_sub_one`: Landau's bound
  `|G| ≤ k ^ 2 ^ (k - 1)`, where `k` is the number of conjugacy classes of `G`.
* `TauCeti.natCard_le_pow_two_pow_sub_one_of_natCard_conjClasses_le`: the same bound for any
  upper bound `Q` on the number of conjugacy classes, `|G| ≤ Q ^ 2 ^ (Q - 1)`.

## References

* E. Landau, *Über die Klassenzahl der binären quadratischen Formen von negativer Diskriminante*,
  Math. Ann. 56 (1903), 671–676.
-/

public section

namespace TauCeti

/-- **The class equation in reciprocal form, for the sorted centralizer orders.** The reciprocals
of the centralizer orders of the conjugacy classes of a finite group sum to one. -/
theorem sum_map_one_div_centralizerOrders_eq_one (G : Type*) [Group G] [Finite G] :
    ((centralizerOrders G).map fun d : ℕ ↦ (1 : ℚ) / d).sum = 1 := by
  let _ := Fintype.ofFinite (ConjClasses G)
  rw [sum_map_centralizerOrders]
  refine Eq.trans ?_ (sum_inv_natCard_centralizer_out_eq_one_rat G)
  rw [finsum_eq_sum_of_fintype]
  simp only [one_div]

/-- **Landau's theorem.** A finite group with `k` conjugacy classes has order at most
`k ^ 2 ^ (k - 1)`. For an infinite group, `Nat.card G = 0` and the bound holds trivially. -/
theorem natCard_le_natCard_conjClasses_pow_two_pow_sub_one (G : Type*) [Group G] :
    Nat.card G ≤ Nat.card (ConjClasses G) ^ 2 ^ (Nat.card (ConjClasses G) - 1) := by
  cases finite_or_infinite G
  swap
  · simp [Nat.card_eq_zero_of_infinite]
  have h := Multiset.le_card_pow_two_pow_sub_one_of_sum_one_div_eq_one
    (centralizerOrders G : Multiset ℕ)
    (by rw [Multiset.map_coe, Multiset.sum_coe]; exact sum_map_one_div_centralizerOrders_eq_one G)
    (Multiset.mem_coe.mpr (natCard_mem_centralizerOrders G))
  rwa [Multiset.coe_card, length_centralizerOrders] at h

/-- **Landau's bound for a bounded number of classes.** If a group has at most `Q` conjugacy
classes, then its order is at most `Q ^ 2 ^ (Q - 1)`. -/
theorem natCard_le_pow_two_pow_sub_one_of_natCard_conjClasses_le {G : Type*} [Group G] {Q : ℕ}
    (hQ : Nat.card (ConjClasses G) ≤ Q) :
    Nat.card G ≤ Q ^ 2 ^ (Q - 1) :=
  (natCard_le_natCard_conjClasses_pow_two_pow_sub_one G).trans (monotone_pow_two_pow_sub_one hQ)

end TauCeti
