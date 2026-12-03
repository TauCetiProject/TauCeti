/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.GroupTheory.Coset.Card

/-!
# Odd order of group sections

`TauCeti.Subgroup.odd_card_of_odd_card` and `TauCeti.QuotientGroup.odd_card_of_odd_card`
show that subgroups and coset spaces of odd-order groups have odd cardinality. Together with
the strict cardinality bounds for proper subgroups and for coset spaces of nontrivial subgroups,
these results support induction on group order in the reduction to minimal odd simple groups.
-/

public section

namespace TauCeti

variable {G : Type*} [Group G]

namespace Subgroup

/-- If `G` has odd order, then so does every subgroup `H`. -/
theorem odd_card_of_odd_card {H : Subgroup G} (hG : Odd (Nat.card G)) : Odd (Nat.card H) := by
  have hdvd : Nat.card H ∣ Nat.card G := H.card_subgroup_dvd_card
  exact hG.of_dvd_nat hdvd

end Subgroup

namespace QuotientGroup

/-- If `G` has odd order, then the coset space `G ⧸ H` has odd cardinality, whether or not
`H` is normal. -/
theorem odd_card_of_odd_card {H : Subgroup G} (hG : Odd (Nat.card G)) : Odd (Nat.card (G ⧸ H)) := by
  have hdvd : Nat.card (G ⧸ H) ∣ Nat.card G := H.card_quotient_dvd_card
  exact hG.of_dvd_nat hdvd

end QuotientGroup

end TauCeti
