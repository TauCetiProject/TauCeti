/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Max

/-!
# Minimal elements of dependent products

For the pointwise order on dependent functions, `IsMin.apply` projects a minimal
element to a minimal element of a factor.
-/

public section

/-- Every coordinate of a minimal element of a dependent product is minimal. -/
theorem IsMin.apply {ι : Type*} {α : ι → Type*} [∀ i, Preorder (α i)]
    {x : ∀ i, α i} (hx : IsMin x) (i : ι) : IsMin (x i) := by
  classical
  exact fun _ hb ↦ le_update_self_iff.mp (hx (update_le_self_iff.mpr hb))
