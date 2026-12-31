/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomRecursiveTree.Cycles

/-!
# The permutation of a small recursive tree

Worked checks for the permutation grown by a recursive tree. In a history starting with `(0, 1, 1)`
the vertices `2` and `3` are both attached to the vertex `1`, so the labels `0, 1, 2` form one root
branch. The label `2` is inserted immediately after `0` into the cycle `0 ↦ 1 ↦ 0`, which gives the
cycle `0 ↦ 2 ↦ 1 ↦ 0`. Composing with the transposition on the other side would insert `2`
immediately before `0`. That gives the inverse cycle, with the same set of labels, so the side of
the transposition matters for the permutation but not for its cycle partition.
-/

public section

open Equiv

namespace TauCeti.Examples.RandomRecursiveTree

open TauCeti.RandomRecursiveTree History

variable {h : History}

/-- After the vertex `2` is attached to the vertex `1`, the permutation is `0 ↦ 1 ↦ 0`. -/
theorem cycleProcess_two (h₁ : h 1 = 1) : h.cycleProcess 2 = swap 0 1 := by
  rw [cycleProcess_succ_of_eq_succ (i := 0) (by simpa using h₁),
    Subsingleton.elim (h.cycleProcess 1) 1]
  refine Equiv.ext fun i ↦ ?_
  fin_cases i
  · exact (Perm.insertAfter_some_castSucc 1 0 0).trans (by decide)
  · exact (Perm.insertAfter_some_last 1 0).trans (by decide)

/-- The histories starting with `(0, 1, 1)` give the cycle `0 ↦ 2 ↦ 1 ↦ 0`. -/
theorem cycleProcess_three (h₁ : h 1 = 1) (h₂ : h 2 = 1) :
    h.cycleProcess 3 0 = 2 ∧ h.cycleProcess 3 2 = 1 ∧ h.cycleProcess 3 1 = 0 := by
  rw [cycleProcess_succ_of_eq_succ (i := 0) (by simpa using h₂), cycleProcess_two h₁]
  exact ⟨(Perm.insertAfter_some_castSucc _ 0 0).trans (by decide),
    (Perm.insertAfter_some_last _ 0).trans (by decide),
    (Perm.insertAfter_some_castSucc _ 0 1).trans (by decide)⟩

/-- Composing with the transposition of `0` and `2` on the left, instead of on the right, gives the
inverse of the cycle `0 ↦ 2 ↦ 1 ↦ 0`. -/
theorem swap_mul_insertAfter_none (h₁ : h 1 = 1) (h₂ : h 2 = 1) :
    swap 0 2 * (h.cycleProcess 2).insertAfter none = (h.cycleProcess 3)⁻¹ := by
  obtain ⟨h0, h2, h1⟩ := cycleProcess_three h₁ h₂
  rw [cycleProcess_two h₁]
  refine Equiv.ext fun i ↦ (Perm.inv_eq_iff_eq.mpr ?_).symm
  have e0 : (swap (0 : Fin 2) 1).insertAfter none 0 = 1 := Perm.insertAfter_none_castSucc _ 0
  have e1 : (swap (0 : Fin 2) 1).insertAfter none 1 = 0 := Perm.insertAfter_none_castSucc _ 1
  have e2 : (swap (0 : Fin 2) 1).insertAfter none 2 = 2 := Perm.insertAfter_none_last _
  fin_cases i
  · simp [e0, swap_apply_of_ne_of_ne, h1]
  · simp [e1, h2]
  · simp [e2, h0]

end TauCeti.Examples.RandomRecursiveTree
