/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Quiver.LoopPower
public import Mathlib.Combinatorics.Quiver.Symmetric

/-!
# Changing the base point of a power

A cut into two paths can be moved through any number of turns around a loop.
Reversing the traversal also commutes with taking powers.
-/

public section

namespace Quiver.Path

variable {V : Type*} [Quiver V] {a b : V}

/-- Moving the initial segment of a loop past a power changes the base point. -/
theorem loopPow_comp_rotate (p : Path a b) (q : Path b a) (n : ℕ) :
    ((p.comp q).loopPow n).comp p = p.comp ((q.comp p).loopPow n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [loopPow_succ, loopPow_succ, comp_assoc, comp_assoc, ← comp_assoc _ p, ih,
      comp_assoc]

/-- A power after a change of base point occurs within one extra turn. -/
theorem loopPow_rotate_succ (p : Path a b) (q : Path b a) (n : ℕ) :
    (p.comp q).loopPow (n + 1) = p.comp (((q.comp p).loopPow n).comp q) := by
  rw [loopPow_succ, ← comp_assoc, loopPow_comp_rotate, comp_assoc]

/-- The extra turn in the recursion can also be taken first. -/
theorem loopPow_succ_left (p : Path a a) (n : ℕ) :
    p.loopPow (n + 1) = p.comp (p.loopPow n) := by
  rw [Nat.add_comm, loopPow_add, loopPow_one]

/-- Reverse each copy of a closed path. -/
@[simp]
theorem reverse_loopPow [HasReverse V] (p : Path a a) (n : ℕ) :
    (p.loopPow n).reverse = p.reverse.loopPow n := by
  induction n with
  | zero => simp [Path.reverse]
  | succ n ih => rw [loopPow_succ, reverse_comp, ih, loopPow_succ_left]

end Quiver.Path
