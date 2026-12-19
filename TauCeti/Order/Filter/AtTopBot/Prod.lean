/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Interval.Set.Defs

import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Prod

/-!
# Properties holding near both ends, outside a large interval

A property of the points of a linear order that holds near `-∞` and near `∞` holds outside
`(a, b)` for every `a` far enough to the left and every `b` far enough to the right
(`TauCeti.eventually_le_and_forall_notMem_Ioo`), an eventual statement along `atBot ×ˢ atTop`.
For a path converging at `±∞` to points of an open set, such as invertible operators, it chooses
the intervals outside which the path stays in the set.
-/

public section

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
