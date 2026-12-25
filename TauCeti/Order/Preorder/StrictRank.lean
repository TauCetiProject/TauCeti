/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.Preorder.Finite

/-!
# Strict ranks in a linear order

In a linear order, the strict ranks `strictRank x i = #{j | x j < x i}` of the entries of a finite
tuple compare exactly as the entries do (`TauCeti.strictRank_le_strictRank_iff`,
`TauCeti.strictRank_lt_strictRank_iff`, `TauCeti.strictRank_eq_strictRank_iff`). With
`TauCeti.strictRank_lt_card` they renumber the values of any finite family by elements of
`Fin (Fintype.card ι)`.
-/

public section

namespace TauCeti

variable {ι α : Type*} [Fintype ι] [LinearOrder α]

/-- Strict ranks order the entries as the entries themselves are ordered. -/
@[simp]
theorem strictRank_le_strictRank_iff {x : ι → α} {i j : ι} :
    strictRank x i ≤ strictRank x j ↔ x i ≤ x j :=
  ⟨fun h ↦ not_lt.1 fun hji ↦ h.not_gt (strictRank_lt_strictRank_of_lt hji),
    strictRank_le_strictRank_of_le⟩

/-- Strict ranks strictly order the entries as the entries themselves are ordered. -/
@[simp]
theorem strictRank_lt_strictRank_iff {x : ι → α} {i j : ι} :
    strictRank x i < strictRank x j ↔ x i < x j := by
  simpa only [not_le] using strictRank_le_strictRank_iff.not

/-- Two entries have the same strict rank exactly when they are equal. -/
@[simp]
theorem strictRank_eq_strictRank_iff {x : ι → α} {i j : ι} :
    strictRank x i = strictRank x j ↔ x i = x j := by
  simp only [le_antisymm_iff, strictRank_le_strictRank_iff]

end TauCeti
