/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.Data.Int.Init
public import Mathlib.Logic.Function.Basic

/-!
# Recursions over the integers with surjective steps

A sequence indexed by `ℤ` can be defined by a recursion `s (k + 1) = E k (s k)` if the steps `E k`
with `k < 0` are surjective: starting from `s 0`, one applies `E k` upwards and chooses preimages
downwards. The terms may lie in a family of types that depends on the index.

## Main results

* `Int.exists_forall_add_one_eq`: the recursion has a solution with any given value in degree `0`.
-/

public section

namespace Int

/-- A recursion `s (k + 1) = E k (s k)` over the integers, whose steps in negative degrees are
surjective, has a solution with values in any family of types and with any given value in degree
`0`. -/
theorem exists_forall_add_one_eq {A : ℤ → Sort*} (a : A 0) (E : ∀ k, A k → A (k + 1))
    (hE : ∀ k < 0, Function.Surjective (E k)) :
    ∃ s : ∀ k, A k, s 0 = a ∧ ∀ k, s (k + 1) = E k (s k) := by
  have h (k : ℤ) : k - 1 + 1 = k := sub_add_cancel k 1
  let s (k : ℤ) : A k := Int.inductionOn' k 0 a (fun k _ x ↦ E k x)
    fun k hk x ↦ Function.surjInv (hE (k - 1) (by lia)) (cast (congrArg A (h k).symm) x)
  refine ⟨s, Int.inductionOn'_self, fun k ↦ ?_⟩
  rcases le_or_gt 0 k with hk | hk
  · exact Int.inductionOn'_add_one hk
  · obtain ⟨j, rfl⟩ : ∃ j, k = j - 1 := ⟨k + 1, by lia⟩
    have hj : s (j - 1) =
        Function.surjInv (hE (j - 1) hk) (cast (congrArg A (h j).symm) (s j)) :=
      Int.inductionOn'_sub_one (by lia)
    rw [hj, Function.surjInv_eq (hE (j - 1) hk)]
    exact eq_cast_iff_heq.mpr (by rw [h])

end Int
