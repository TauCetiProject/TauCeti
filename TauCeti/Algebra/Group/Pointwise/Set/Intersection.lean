/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic

/-!
# Intersections of translates

When two right translates meet, their translation parameters differ by a product
of an inverse from the first set and an element of the second set.
-/

public section

open scoped Pointwise

namespace Set

/-- If right translates of `S` and `T` meet and `U` contains the inverses from `S`,
the first translation parameter belongs to the corresponding translate of `U * T`. -/
@[to_additive /-- If right translates of `S` and `T` meet and `U` contains the negatives from
`S`, the first translation parameter belongs to the corresponding translate of `U + T`. -/]
theorem mem_image_mul_right_of_inter_nonempty {H : Type*} [Group H] {S T U : Set H}
    {x y : H} (h : ∀ u ∈ S, u⁻¹ ∈ U) (hi : ((· * x) '' S ∩ (· * y) '' T).Nonempty) :
    x ∈ (· * y) '' (U * T) := by
  obtain ⟨_, ⟨u, hu, rfl⟩, v, hv, he⟩ := hi
  dsimp only at he
  refine ⟨u⁻¹ * v, mul_mem_mul (h _ hu) hv, ?_⟩
  simp only [mul_assoc, he, inv_mul_cancel_left]

end Set
