/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Atoms
public import Mathlib.Order.CompactlyGenerated.Basic

/-!
# Atoms, coatoms and covers in closed intervals

For `a ≤ b`, the atoms of the interval `[a, b]` are its elements that cover `a`, and its coatoms
are the elements that `b` covers. Mathlib has the corresponding statements for the intervals
`Set.Ici a` (`Set.Ici.isAtom_iff`) and `Set.Iic b` (`Set.Iic.isCoatom_iff`). These lemmas turn
statements about the atoms of an interval into statements about covers of the ambient order.

In a compactly generated lattice, every interval `[a, b]` with `a < b` contains a pair of elements
one of which covers the other.

## Main results

* `Set.Icc.isAtom_iff`, `Set.Icc.isCoatom_iff`: the atoms and the coatoms of `[a, b]`.
* `exists_le_covBy_le_of_isCompactlyGenerated`: a compactly generated lattice is weakly atomic,
  that is, between `a < b` there is a covering pair.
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

/-- **A compactly generated lattice is weakly atomic**: between any two elements `a < b` there is a
covering pair `a ≤ x ⋖ y ≤ b`. -/
theorem exists_le_covBy_le_of_isCompactlyGenerated {α : Type*} [CompleteLattice α]
    [IsCompactlyGenerated α] {a b : α} (h : a < b) : ∃ x y, a ≤ x ∧ x ⋖ y ∧ y ≤ b := by
  obtain ⟨c, hc, hcb, hca⟩ : ∃ c, IsCompactElement c ∧ c ≤ b ∧ ¬ c ≤ a := by
    by_contra! H
    refine h.not_ge ?_
    rw [← sSup_compact_le_eq b]
    exact sSup_le fun c hc ↦ H c hc.1 hc.2
  obtain ⟨x, hax, ⟨hxb, hcx⟩, hmax⟩ := zorn_le_nonempty₀ {x | x ≤ b ∧ ¬ c ≤ x}
    (fun s hs hchain y hy ↦ ⟨sSup s, ⟨sSup_le fun z hz ↦ (hs hz).1, fun hle ↦ by
      obtain ⟨z, hz, hcz⟩ := (isCompactElement_iff_le_of_directed_sSup_le c).1 hc s ⟨y, hy⟩
        hchain.directedOn hle
      exact (hs hz).2 hcz⟩, fun _ ↦ le_sSup⟩) a ⟨h.le, hca⟩
  -- By maximality of `x`, every `z` with `x < z ≤ b` is above `c`, so `x ⊔ c` covers `x`.
  refine ⟨x, x ⊔ c, hax, ⟨left_lt_sup.2 hcx, fun z hxz hz ↦ hz.not_ge (sup_le hxz.le ?_)⟩,
    sup_le hxb hcb⟩
  by_contra hcz
  exact hxz.not_ge (hmax ⟨hz.le.trans (sup_le hxb hcb), hcz⟩ hxz.le)
