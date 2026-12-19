/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic

/-!
# Intersections of translates

When two right translates meet, their translation parameters differ by a product
of an inverse from the first set and an element of the second set.
-/

public section

open scoped Pointwise

namespace Set

/-- When two right translates meet, their parameters differ by a product in `S⁻¹ * T`. -/
@[to_additive /-- When two right translates meet, their parameters differ by a sum in
`-S + T`. -/]
theorem mul_inv_mem_inv_mul_of_inter_nonempty {H : Type*} [Group H] {S T : Set H}
    {x y : H} (hi : ((· * x) '' S ∩ (· * y) '' T).Nonempty) :
    x * y⁻¹ ∈ S⁻¹ * T := by
  obtain ⟨u, v, ⟨hu, hv⟩, he⟩ :=
    (op_smul_inter_nonempty_iff (s := S) (t := (· * y) '' T) (x := MulOpposite.op x)).mp hi
  obtain ⟨w, hw, rfl⟩ := hv
  change u⁻¹ * (w * y) = x at he
  rw [← he, ← mul_assoc, mul_inv_cancel_right]
  exact mul_mem_mul (inv_mem_inv.mpr hu) hw

end Set
