/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Prod

/-!
# Windows along `atBot ×ˢ atTop`

Along the product filter `atBot ×ˢ atTop` on pairs `(a, b)`, which sends the left endpoint of a
window `[a, b]` to `-∞` and the right endpoint to `∞`, the window is eventually nonempty:
`a ≤ b` (`Filter.eventually_fst_le_snd_atBot_prod_atTop`).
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
