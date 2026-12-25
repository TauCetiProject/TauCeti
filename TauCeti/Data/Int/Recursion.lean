/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Equiv.Defs
import Mathlib.Data.Int.Init

/-!
# Two-sided recursion on the integers

A first-order recursion `g (j + 1) = e j (g j)` on `ℤ` whose steps `e j` are bijections has a
solution with any prescribed value at `0`: iterate the steps upwards and their inverses downwards.
-/

public section

namespace TauCeti.Int

/-- A recursion on `ℤ` with invertible steps has a solution with any prescribed value at `0`. -/
theorem exists_forall_add_one_eq {α : Type*} (e : ℤ → Equiv.Perm α) (a : α) :
    ∃ g : ℤ → α, g 0 = a ∧ ∀ j, g (j + 1) = e j (g j) := by
  let g (j : ℤ) : α :=
    j.inductionOn' 0 a (fun k _ x ↦ e k x) (fun k _ x ↦ (e (k - 1)).symm x)
  refine ⟨g, Int.inductionOn'_self, fun j ↦ ?_⟩
  by_cases hj : 0 ≤ j
  · exact Int.inductionOn'_add_one hj
  · have h : g (j + 1 - 1) = (e (j + 1 - 1)).symm (g (j + 1)) :=
      Int.inductionOn'_sub_one (by omega)
    rw [Int.add_sub_cancel] at h
    rw [h, Equiv.apply_symm_apply]

end TauCeti.Int
