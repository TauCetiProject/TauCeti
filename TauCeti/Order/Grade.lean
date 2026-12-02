/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.Grade
import TauCeti.Order.Pi

/-!
# Natural-number gradings of products

A finite product of naturally graded orders has the coordinate-sum grading `Pi.gradeOrder`.
In particular, for a product of finite chains this is the rank used to specify symmetric
chain decompositions. The bound `TauCeti.grade_piFin_le` gives the sum of the coordinate
maxima as an upper bound for this rank.
-/

public section

open scoped BigOperators

namespace Fin

/-- Grade a finite chain by its value, sending minimal elements to zero. -/
instance gradeMinOrder (n : ℕ) : GradeMinOrder ℕ (Fin n) :=
  GradeMinOrder.finToNat n

/-- The natural grade of a point in a finite chain is its value. -/
@[simp] theorem grade_eq_val {n : ℕ} (x : Fin n) : grade ℕ x = (x : ℕ) := rfl

end Fin

namespace Pi

variable {ι : Type*} {α : ι → Type*} [Fintype ι] [∀ i, PartialOrder (α i)]

/-- Grade a finite product of naturally graded orders by the sum of its coordinate grades. -/
instance gradeOrder [∀ i, GradeOrder ℕ (α i)] : GradeOrder ℕ (∀ i, α i) where
  grade x := ∑ i, grade ℕ (x i)
  grade_strictMono := by
    intro x y h
    obtain ⟨hle, i, hi⟩ := Pi.lt_def.mp h
    exact Finset.sum_lt_sum (fun j _ ↦ grade_mono (hle j))
      ⟨i, Finset.mem_univ i, grade_strictMono hi⟩
  covBy_grade := by
    intro x y h
    obtain ⟨i, hi, heq⟩ := Pi.covBy_iff.mp h
    classical
    apply Nat.covBy_iff_add_one_eq.mpr
    have hstep : grade ℕ (x i) + 1 = grade ℕ (y i) :=
      Nat.covBy_iff_add_one_eq.mp (CovBy.grade ℕ hi)
    have hsum : ∑ j ∈ Finset.univ.erase i, grade ℕ (x j) =
        ∑ j ∈ Finset.univ.erase i, grade ℕ (y j) :=
      Finset.sum_congr rfl fun j hj ↦ congrArg (grade ℕ) (heq j (Finset.ne_of_mem_erase hj))
    have hx := Finset.sum_erase_add Finset.univ (fun j ↦ grade ℕ (x j)) (Finset.mem_univ i)
    have hy := Finset.sum_erase_add Finset.univ (fun j ↦ grade ℕ (y j)) (Finset.mem_univ i)
    omega

/-- The natural grade in a finite product is the sum of the coordinate grades. -/
@[simp] theorem grade_eq_sum [∀ i, GradeOrder ℕ (α i)] (x : ∀ i, α i) :
    grade ℕ x = ∑ i, grade ℕ (x i) := rfl

/-- In a finite product, minimal elements have grade zero if they do in every factor. -/
instance gradeMinOrder [∀ i, GradeMinOrder ℕ (α i)] : GradeMinOrder ℕ (∀ i, α i) where
  toGradeOrder := Pi.gradeOrder
  isMin_grade := by
    intro x hx
    have hzero : (∑ i, grade ℕ (x i)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ isMin_iff_eq_bot.mp ((hx.apply i).grade ℕ)
    have hgrade : grade ℕ x = 0 := (Pi.grade_eq_sum x).trans hzero
    exact isMin_iff_eq_bot.mpr hgrade

end Pi

namespace TauCeti

variable {ι : Type*} {t : ι → ℕ}

/-- The grade of a point with coordinates in `Fin (t i + 1)` is at most `∑ i, t i`. -/
theorem grade_piFin_le [Fintype ι] (x : (i : ι) → Fin (t i + 1)) : grade ℕ x ≤ ∑ i, t i := by
  simp only [Pi.grade_eq_sum, Fin.grade_eq_val]
  exact Finset.sum_le_sum fun i _ ↦ Nat.le_of_lt_succ (x i).isLt

end TauCeti
