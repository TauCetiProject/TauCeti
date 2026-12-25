/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Atoms

/-!
# Atoms and coatoms of closed intervals

For `a ≤ b`, the atoms of the interval `[a, b]` are its elements that cover `a`, and its coatoms
are the elements that `b` covers. Mathlib has the corresponding statements for the intervals
`Set.Ici a` (`Set.Ici.isAtom_iff`) and `Set.Iic b` (`Set.Iic.isCoatom_iff`). These lemmas turn
statements about the atoms of an interval into statements about covers of the ambient order.

## Main results

* `Set.Icc.isAtom_iff`, `Set.Icc.isCoatom_iff`: the atoms and the coatoms of `[a, b]`.
-/

public section

namespace Set.Icc

variable {α : Type*} [PartialOrder α] {a b : α}

/-- The atoms of `[a, b]` are its elements that cover `a`. -/
@[to_dual (rename := a ↔ b) (attr := simp)
/-- The coatoms of `[a, b]` are its elements that `b` covers. -/]
theorem isAtom_iff [Fact (a ≤ b)] {x : Icc a b} : IsAtom x ↔ a ⋖ x := by
  rw [← bot_covBy_iff, ← OrdConnected.apply_covBy_apply_iff (OrderEmbedding.subtype (· ∈ Icc a b))
    (by rw [OrderEmbedding.coe_subtype, Subtype.range_coe]; exact ordConnected_Icc),
    OrderEmbedding.coe_subtype, Icc.coe_bot]

end Set.Icc
