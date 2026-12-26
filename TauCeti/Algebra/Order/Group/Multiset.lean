/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.Data.Multiset.Filter
import TauCeti.Data.Multiset.Filter

/-!
# Negation-symmetric multisets in an ordered additive group

A multiset `t` in a linearly ordered additive group that is symmetric under negation has as many
negative as positive elements, so `card t` is the multiplicity of `0` plus twice the number of
positive elements. For the weights of the adjoint representation of a reductive group on its Lie
algebra this is `dim = h^0 + 2 A`.

## Main results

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

end Multiset
