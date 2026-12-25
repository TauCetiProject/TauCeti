/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.Grade

/-!
# The dual of an order graded by the natural numbers

Mathlib grades the dual `αᵒᵈ` of an `𝕆`-graded order by `𝕆ᵒᵈ`. When `𝕆 = ℕ` and `α` has a greatest
element, reflecting the grades makes them natural numbers again: if `⊤` has grade `n`, then `αᵒᵈ`
is graded by `n - ρ`, where `ρ` is the grade of `α`. The minimal element `⊤` of `αᵒᵈ` has grade `0`,
so this is a `GradeMinOrder ℕ αᵒᵈ`, whether or not minimal elements of `α` have grade `0`.

## Main definitions

* `OrderDual.gradeMinOrderNat`: the grading of `αᵒᵈ` by `ℕ`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §3.2, pp. 283–284.
-/

public section

open OrderDual

namespace OrderDual

variable {α : Type*} [PartialOrder α] [OrderTop α] [GradeOrder ℕ α]

/-- The dual of an `ℕ`-graded order with a greatest element is graded by the grade of `⊤` minus the
grade. -/
instance gradeMinOrderNat : GradeMinOrder ℕ αᵒᵈ :=
  .ofCovBy (fun a => grade ℕ (⊤ : α) - grade ℕ (ofDual a))
    (fun a h => by rw [h.ofDual.eq_top, Nat.sub_self])
    fun a b h => by
      have h₁ := h.ofDual.grade_eq_add_one
      have h₂ : grade ℕ (ofDual a) ≤ grade ℕ (⊤ : α) := grade_mono le_top
      omega

/-- The grade of an element in the dual order is the grade of `⊤` minus its grade.
`simp` proves this by `GradeMinOrder.grade_ofCovBy`. -/
theorem grade_toDual_eq_sub (a : α) : grade ℕ (toDual a) = grade ℕ (⊤ : α) - grade ℕ a := by
  rw [gradeMinOrderNat, GradeMinOrder.grade_ofCovBy, ofDual_toDual]

end OrderDual
