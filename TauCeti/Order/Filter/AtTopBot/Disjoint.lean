/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Disjoint images of `atTop`

The images of the filters `atTop` under two maps are disjoint exactly when the maps take different
values far out (`Filter.disjoint_map_atTop_iff`). For maps defined on rays this says that two rays
whose ends converge to disjoint filters do not meet far out.
-/

public section

open Set

namespace Filter

variable {α β γ : Type*} [Preorder α] [Preorder β]

/-- The images of `atTop` under two maps `f` and `g` are disjoint exactly when `f x ≠ g y` for all
large enough `x` and `y`. -/
theorem disjoint_map_atTop_iff [IsDirectedOrder α] [Nonempty α] [IsDirectedOrder β] [Nonempty β]
    {f : α → γ} {g : β → γ} :
    Disjoint (map f atTop) (map g atTop) ↔ ∃ a b, ∀ x, a ≤ x → ∀ y, b ≤ y → f x ≠ g y := by
  rw [(atTop_basis.map f).disjoint_iff (atTop_basis.map g)]
  simp [disjoint_left, eq_comm]

end Filter
