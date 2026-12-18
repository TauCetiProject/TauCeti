/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Filter.Prod
public import Mathlib.Order.Interval.Set.Defs

import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Windows along `atBot ×ˢ atTop`

Along the product filter `atBot ×ˢ atTop` on pairs `(a, b)`, which sends the left endpoint of a
window `[a, b]` to `-∞` and the right endpoint to `∞`, the window is eventually nonempty:
`a ≤ b` (`Filter.eventually_fst_le_snd_atBot_prod_atTop`).

A property of the points of a linear order that holds near `-∞` and near `∞` holds outside
`(a, b)` for every `a` far enough to the left and every `b` far enough to the right
(`TauCeti.eventually_le_and_forall_notMem_Ioo`), an eventual statement along `atBot ×ˢ atTop`.
For a path converging at `±∞` to points of an open set, such as invertible operators, it chooses
the intervals outside which the path stays in the set.
-/

public section

namespace Filter

/-- Along `atBot ×ˢ atTop`, the first coordinate is eventually at most the second. -/
theorem eventually_fst_le_snd_atBot_prod_atTop {α : Type*} [Preorder α] :
    ∀ᶠ t : α × α in atBot ×ˢ atTop, t.1 ≤ t.2 := by
  rcases isEmpty_or_nonempty α with hα | hα
  · exact .of_forall fun t ↦ isEmptyElim t.1
  obtain ⟨c⟩ := hα
  filter_upwards [prod_mem_prod (Iic_mem_atBot c) (Ici_mem_atTop c)] with t ht
  exact le_trans ht.1 ht.2

end Filter

open Filter

namespace TauCeti

/-- A property holding near `-∞` and near `∞` holds outside `(a, b)` for every `a` far enough to
the left and every `b` far enough to the right, and then `a ≤ b`. -/
theorem eventually_le_and_forall_notMem_Ioo {α : Type*} [LinearOrder α] [Nonempty α]
    {p : α → Prop} (hbot : ∀ᶠ s in atBot, p s) (htop : ∀ᶠ s in atTop, p s) :
    ∀ᶠ ab in atBot ×ˢ atTop, ab.1 ≤ ab.2 ∧ ∀ s ∉ Set.Ioo ab.1 ab.2, p s := by
  obtain ⟨a₀, ha₀⟩ := eventually_atBot.1 hbot
  obtain ⟨b₀, hb₀⟩ := eventually_atTop.1 htop
  filter_upwards [(eventually_le_atBot (min a₀ b₀)).prod_mk (eventually_ge_atTop (max a₀ b₀))]
    with ⟨a, b⟩ ⟨ha, hb⟩
  refine ⟨ha.trans ((min_le_right _ _).trans ((le_max_right _ _).trans hb)), fun s hs ↦ ?_⟩
  rcases not_and_or.1 hs with h | h
  · exact ha₀ s ((not_lt.1 h).trans (ha.trans (min_le_left _ _)))
  · exact hb₀ s ((le_max_right _ _).trans (hb.trans (not_lt.1 h)))

end TauCeti
