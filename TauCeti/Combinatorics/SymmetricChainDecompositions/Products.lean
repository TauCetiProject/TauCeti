/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.Grade

/-!
# Grading finite products of chains

Using `Pi.covBy_iff` and `Fin.covBy_iff`, `piFin_covBy_iff` describes covers as
unit increases in one coordinate. The instance `piFinGradeOrder` grades finite
products by their coordinate sum (`grade_piFin`), and `grade_piFin_le` bounds that
grade by the sum of the coordinate maxima.
-/

public section

open scoped BigOperators

namespace TauCeti

variable {ι : Type*} {n : ι → ℕ}

/-- A cover in a product of `Fin` chains increases one coordinate by one and leaves
all other coordinates unchanged. -/
theorem piFin_covBy_iff {x y : (i : ι) → Fin (n i)} :
    x ⋖ y ↔ ∃ i, (x i : ℕ) + 1 = (y i : ℕ) ∧ ∀ j ≠ i, x j = y j := by
  simp only [Pi.covBy_iff, Fin.covBy_iff, Nat.covBy_iff_add_one_eq]

/-- Grade a finite product of `Fin` chains by the sum of its coordinates. -/
instance piFinGradeOrder [Fintype ι] : GradeOrder ℕ ((i : ι) → Fin (n i)) where
  grade x := ∑ i, (x i : ℕ)
  grade_strictMono := by
    intro x y h
    obtain ⟨hle, i, hi⟩ := Pi.lt_def.mp h
    exact Finset.sum_lt_sum (fun j _ ↦ Fin.le_iff_val_le_val.mp (hle j))
      ⟨i, Finset.mem_univ i, Fin.lt_def.mp hi⟩
  covBy_grade := by
    intro x y h
    obtain ⟨i, hi, heq⟩ := piFin_covBy_iff.mp h
    classical
    apply Nat.covBy_iff_add_one_eq.mpr
    have hsum : ∑ j ∈ Finset.univ.erase i, (x j : ℕ) =
        ∑ j ∈ Finset.univ.erase i, (y j : ℕ) :=
      Finset.sum_congr rfl fun j hj ↦ congrArg Fin.val (heq j (Finset.ne_of_mem_erase hj))
    have hx := Finset.sum_erase_add Finset.univ (fun j ↦ (x j : ℕ)) (Finset.mem_univ i)
    have hy := Finset.sum_erase_add Finset.univ (fun j ↦ (y j : ℕ)) (Finset.mem_univ i)
    rw [← hx, ← hy, Nat.add_assoc, hi, hsum]

/-- The grade in a finite product of `Fin` chains is the sum of the coordinate values. -/
@[simp] theorem grade_piFin [Fintype ι] (x : (i : ι) → Fin (n i)) :
    grade ℕ x = ∑ i, (x i : ℕ) := rfl

/-- The grade in a finite product of `Fin` chains is bounded by the sum of the
coordinate upper bounds. -/
theorem grade_piFin_le [Fintype ι] (x : (i : ι) → Fin (n i)) : grade ℕ x ≤ ∑ i, (n i - 1) := by
  rw [grade_piFin]
  exact Finset.sum_le_sum fun i _ ↦ Nat.le_sub_one_of_lt (x i).isLt

end TauCeti
