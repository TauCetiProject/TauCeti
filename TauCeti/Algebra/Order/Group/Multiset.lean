/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Data.Multiset.Filter
import TauCeti.Data.Multiset.Filter

/-!
# Signs and negation in multisets

A multiset `t` in a linearly ordered additive group that is symmetric under negation has as many
negative as positive elements, so `card t` is the multiplicity of `0` plus twice the number of
positive elements. For the weights of the adjoint representation of a reductive group on its Lie
algebra this is `dim = h^0 + 2 A`.

An integer multiset is determined by its positive parts, negative parts and number of zeros.
Its sum is the sum of the positive parts minus the sum of the negative parts.

## Main results

* `Multiset.sum_map_toNat_sub_sum_map_toNat_neg`: the difference of the two part sums.
* `Multiset.eq_map_toNat_add_map_neg_toNat_add_replicate`: reconstruction from the two parts
  and the multiplicity of zero.
* `Multiset.card_eq_count_zero_add_two_mul_countP_pos`: if `t.map Neg.neg = t` then
  `card t = count 0 t + 2 * countP (0 < ·) t`.
-/

public section

namespace Multiset

/-- A multiset in a linearly ordered additive group that is symmetric under negation has as many
negative as positive elements, so its cardinality is the multiplicity of `0` plus twice the number
of positive elements. -/
theorem card_eq_count_zero_add_two_mul_countP_pos {α : Type*} [AddCommGroup α] [LinearOrder α]
    [IsOrderedAddMonoid α] (t : Multiset α) (ht : t.map Neg.neg = t) :
    card t = count 0 t + 2 * countP (0 < ·) t := by
  -- Negation exchanges the negative and the positive elements.
  have hneg : countP (· < 0) t = countP (0 < ·) t := by
    conv_lhs => rw [← ht]
    rw [countP_map]
    simp [countP_eq_card_filter]
  have h := t.card_eq_countP_gt_add_countP_lt_add_count 0
  omega

/-- The sum of an integer multiset is the difference of the sums of its positive and
negative parts. -/
theorem sum_map_toNat_sub_sum_map_toNat_neg (s : Multiset ℤ) :
    ((s.map Int.toNat).sum : ℤ) - ((s.map Neg.neg).map Int.toNat).sum = s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Nat.cast_add]
    rw [← ih, add_sub_add_comm, Int.toNat_sub_toNat_neg a]

/-- Recover a multiset of integers from its positive and negative parts and count of zeros. -/
theorem eq_map_toNat_add_map_neg_toNat_add_replicate (s : Multiset ℤ) :
    s = (((s.map Int.toNat).filter (0 < ·)).map Nat.cast) +
      ((((s.map Neg.neg).map Int.toNat).filter (0 < ·)).map fun n : ℕ ↦ -(n : ℤ)) +
      Multiset.replicate (s.count 0) 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rcases lt_trichotomy a 0 with ha | ha | ha
    · simpa [ha, ha.ne.symm, ha.le] using ih
    · subst a
      simpa using ih
    · simpa [ha, ha.ne, ha.le] using ih

end Multiset
