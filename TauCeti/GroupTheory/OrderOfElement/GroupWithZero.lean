/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.OrderOfElement

/-!
# Finite order in groups with zero

The finite-order criterion for inversion also applies to field elements without first
passing to the unit group.
-/

public section

/-- In a group with zero, inversion preserves and reflects finite order. -/
@[simp] theorem isOfFinOrder_inv_iff₀ {G : Type*} [GroupWithZero G] {z : G} :
    IsOfFinOrder z⁻¹ ↔ IsOfFinOrder z := by
  simp only [isOfFinOrder_iff_pow_eq_one, inv_pow, inv_eq_one]
