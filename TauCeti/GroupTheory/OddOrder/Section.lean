/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.GroupTheory.Coset.Card
import Mathlib.Algebra.Group.Subgroup.Finite

/-!
# Odd order and cardinality of group sections

`TauCeti.Subgroup.odd_card_of_odd_card` and `TauCeti.QuotientGroup.odd_card_of_odd_card`
use the divisibility lemmas in `Mathlib.GroupTheory.Coset.Card` to pass odd order to
subgroups and coset spaces. `TauCeti.Subgroup.card_lt_card_of_ne_top` and
`TauCeti.QuotientGroup.card_lt_card_of_ne_bot` give strict decreases in finite groups.
-/

public section

namespace TauCeti

variable {G : Type*} [Group G]

namespace Subgroup

/-- If `G` has odd order, then so does every subgroup `H`. -/
theorem odd_card_of_odd_card {H : Subgroup G} (hG : Odd (Nat.card G)) : Odd (Nat.card H) := by
  have hdvd : Nat.card H ∣ Nat.card G := H.card_subgroup_dvd_card
  exact hG.of_dvd_nat hdvd

/-- A proper subgroup `H` of a finite group `G` has strictly smaller cardinality. -/
theorem card_lt_card_of_ne_top [Finite G] {H : Subgroup G} (hH : H ≠ ⊤) :
    Nat.card H < Nat.card G := by
  have hlt : Nat.card H < Nat.card (⊤ : Subgroup G) :=
    _root_.Subgroup.card_lt_of_lt hH.lt_top
  rwa [_root_.Subgroup.card_top] at hlt

end Subgroup

namespace QuotientGroup

/-- If `G` has odd order, then the coset space `G ⧸ H` has odd cardinality, whether or not
`H` is normal. -/
theorem odd_card_of_odd_card {H : Subgroup G} (hG : Odd (Nat.card G)) : Odd (Nat.card (G ⧸ H)) := by
  have hdvd : Nat.card (G ⧸ H) ∣ Nat.card G := H.card_quotient_dvd_card
  exact hG.of_dvd_nat hdvd

/-- The coset space `G ⧸ H` of a nontrivial subgroup of a finite group `G` has strictly smaller
cardinality than `G`, whether or not `H` is normal. -/
theorem card_lt_card_of_ne_bot [Finite G] {H : Subgroup G} (hH : H ≠ ⊥) :
    Nat.card (G ⧸ H) < Nat.card G := by
  have hcard : 1 < Nat.card H := H.one_lt_card_iff_ne_bot.mpr hH
  rw [_root_.Subgroup.card_eq_card_quotient_mul_card_subgroup H]
  exact lt_mul_of_one_lt_right Nat.card_pos hcard

end QuotientGroup

end TauCeti
