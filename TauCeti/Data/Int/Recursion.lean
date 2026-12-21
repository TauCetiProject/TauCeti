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

namespace Int

/-- A recursion on `ℤ` with invertible steps has a solution with any prescribed value at `0`. -/
theorem exists_forall_add_one_eq {α : Type*} (e : ℤ → Equiv.Perm α) (a : α) :
    ∃ g : ℤ → α, g 0 = a ∧ ∀ j, g (j + 1) = e j (g j) := by
  let up (m : ℕ) : α := m.rec a fun k x ↦ e k x
  let down (m : ℕ) : α := m.rec a fun k x ↦ (e (.negSucc k)).symm x
  refine ⟨fun | .ofNat m => up m | .negSucc m => down (m + 1), rfl, fun j ↦ ?_⟩
  match j with
  | .ofNat m => rfl
  | .negSucc 0 => exact ((e (.negSucc 0)).apply_symm_apply a).symm
  | .negSucc (m + 1) => exact ((e (.negSucc (m + 1))).apply_symm_apply (down (m + 1))).symm

end Int
