/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Interval.Set.Basic

/-!
# Interval set identities in a preorder

This file collects intersection identities for intervals in a preorder, extending
`Mathlib.Order.Interval.Set.Basic`.

* `Set.Ioi_inter_Icc_of_le`: when `b ≤ a`, the part of `Ioi a` inside `Icc b c` is `Ioc a c`.
-/

public section

namespace Set

/-- When `b ≤ a`, the part of `Ioi a` inside `Icc b c` is `Ioc a c`. -/
theorem Ioi_inter_Icc_of_le {α : Type*} [Preorder α] {a b c : α} (h : b ≤ a) :
    Ioi a ∩ Icc b c = Ioc a c := by
  rw [← Ici_inter_Iic, ← inter_assoc, inter_eq_left.2 (Ioi_subset_Ici h), Ioi_inter_Iic]

end Set
