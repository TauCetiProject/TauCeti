/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.Data.Int.Init
public import Mathlib.Logic.Equiv.Defs

/-!
# Recursions over the integers with invertible steps

A sequence indexed by `ℤ` can be defined by a recursion `s (k + 1) = E k (s k)` if the steps `E k`
are invertible: starting from `s 0`, one applies `E k` upwards and its inverse downwards. The terms
may lie in a family of types that depends on the index.

## Main results

* `Int.exists_forall_add_one_eq`: the recursion has a solution with any given value in degree `0`.
-/

public section

namespace Int

/-- A recursion `s (k + 1) = E k (s k)` over the integers with invertible steps has a solution with
values in any family of types and with any given value in degree `0`. -/
theorem exists_forall_add_one_eq {A : ℤ → Type*} (a : A 0) (E : ∀ k, A k ≃ A (k + 1)) :
    ∃ s : ∀ k, A k, s 0 = a ∧ ∀ k, s (k + 1) = E k (s k) := by
  have h (k : ℤ) : k - 1 + 1 = k := sub_add_cancel k 1
  let s (k : ℤ) : A k := Int.inductionOn' k 0 a (fun k _ x ↦ E k x)
    fun k _ x ↦ (E (k - 1)).symm (cast (congrArg A (h k).symm) x)
  refine ⟨s, Int.inductionOn'_self, fun k ↦ ?_⟩
  rcases le_or_gt 0 k with hk | hk
  · exact Int.inductionOn'_add_one hk
  · obtain ⟨j, rfl⟩ : ∃ j, k = j - 1 := ⟨k + 1, by lia⟩
    have hj : s (j - 1) = (E (j - 1)).symm (cast (congrArg A (h j).symm) (s j)) :=
      Int.inductionOn'_sub_one (by lia)
    rw [hj, Equiv.apply_symm_apply]
    exact eq_cast_iff_heq.mpr (by rw [h])

end Int
