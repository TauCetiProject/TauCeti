/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Lattice.Nat

/-!
# Suprema of natural numbers and multiplication

In `ℕ` the indexed supremum of a family unbounded above is `0` (`Nat.iSup_of_not_bddAbove`).
Multiplication by a constant on the right nevertheless commutes with indexed suprema of arbitrary
families, `Nat.iSup_mul`, with no boundedness hypothesis, so a constant factor can be pulled out
of a supremum of natural numbers without first checking that the family is bounded.
-/

public section

open Set

namespace Nat

/-- Multiplication on the right by a constant commutes with indexed suprema in `ℕ`, with no
boundedness hypothesis: if the family is unbounded, both sides are `0`. -/
theorem iSup_mul {ι : Sort*} (f : ι → ℕ) (d : ℕ) : (⨆ i, f i) * d = ⨆ i, f i * d := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  by_cases hf : BddAbove (range f)
  · have hfd : BddAbove (range fun i ↦ f i * d) :=
      ⟨_, forall_mem_range.2 fun i ↦ Nat.mul_le_mul_right d (le_ciSup hf i)⟩
    obtain ⟨i, hi⟩ := Nat.sSup_mem (range_nonempty f) hf
    refine le_antisymm ?_ (ciSup_le fun j ↦ Nat.mul_le_mul_right d (le_ciSup hf j))
    rw [iSup, ← hi]
    exact le_ciSup hfd i
  rcases d.eq_zero_or_pos with rfl | hd
  · simp
  have hfd : ¬ BddAbove (range fun i ↦ f i * d) := fun ⟨b, hb⟩ ↦
    hf ⟨b, forall_mem_range.2 fun i ↦
      (Nat.le_mul_of_pos_right (f i) hd).trans (hb (mem_range_self i))⟩
  rw [Nat.iSup_of_not_bddAbove hf, Nat.iSup_of_not_bddAbove hfd, Nat.zero_mul]

end Nat
