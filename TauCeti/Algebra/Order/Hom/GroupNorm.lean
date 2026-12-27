/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.Abs

/-!
# The reverse triangle inequality for unbundled symmetric subadditive functions

Mathlib proves the reverse triangle inequality `|f x - f y| ≤ f (x / y)` for bundled group
seminorms (`abs_sub_map_le_div`). Here it is stated for an arbitrary function `f` on a group that
is subadditive and invariant under inversion, without requiring `f 1 = 0`; such functions, for
instance word lengths, arise as the length functions of random walks on groups.
-/

public section

namespace TauCeti

/-- **Reverse triangle inequality.** A subadditive function `f` on a group that is invariant under
inversion changes by at most `f a` under left multiplication by `a`. -/
@[to_additive /-- **Reverse triangle inequality.** A subadditive function `f` on an additive group
that is invariant under negation changes by at most `f a` under translation by `a`. -/]
theorem abs_map_mul_sub_le_of_map_mul_le_add {α β : Type*} [Group α] [AddCommGroup β]
    [LinearOrder β] [IsOrderedAddMonoid β] {f : α → β} (hmul : ∀ a b, f (a * b) ≤ f a + f b)
    (hinv : ∀ a, f a⁻¹ = f a) (a x : α) : |f (a * x) - f x| ≤ f a := by
  have h := hmul a⁻¹ (a * x)
  rw [inv_mul_cancel_left, hinv] at h
  rw [abs_sub_le_iff, sub_le_iff_le_add, sub_le_iff_le_add]
  exact ⟨hmul a x, h⟩

end TauCeti
