/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Fin.Basic

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card

/-!
# Ranking finitely many values

The values of a function `v` on a finite type, in any linear order, can be replaced by their ranks:
there is `b : κ → Fin t` with `t ≤ Fintype.card κ` that has the same equalities and the same strict
inequalities as `v` (`Fintype.exists_le_card_fin_eq_iff_and_lt_iff`). The levels are the image of
`v`, numbered in increasing order.
-/

public section

open Finset

namespace Fintype

/-- Ranking finitely many values: any `v : κ → α` into a linear order factors through at most
`Fintype.card κ` levels, with equality and order of levels matching those of the values. -/
theorem exists_le_card_fin_eq_iff_and_lt_iff {κ α : Type*} [Fintype κ] [LinearOrder α]
    (v : κ → α) : ∃ t ≤ Fintype.card κ, ∃ b : κ → Fin t,
      ∀ i j, (b i = b j ↔ v i = v j) ∧ (b i < b j ↔ v i < v j) := by
  classical
  set T := univ.image v
  let e := T.orderIsoOfFin rfl
  refine ⟨T.card, card_image_le.trans_eq card_univ,
    fun i ↦ e.symm ⟨v i, mem_image_of_mem v (mem_univ i)⟩, fun i j ↦ ?_⟩
  simp only [e.symm.injective.eq_iff, e.symm.lt_iff_lt, Subtype.mk.injEq, Subtype.mk_lt_mk,
    and_self]

end Fintype
