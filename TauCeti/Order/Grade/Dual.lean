/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.Grade

/-!
# The dual of an order graded by the natural numbers

Mathlib grades the order dual `αᵒᵈ` of an order graded by `𝕆` by the dual `𝕆ᵒᵈ`. If `α` is graded
by `ℕ` and has a greatest element, then `αᵒᵈ` is again graded by `ℕ`, now by the corank
`grade ℕ ⊤ - grade ℕ a`, with minimal elements in grade zero, whether or not minimal elements of `α`
have grade zero.

More generally, a number `m` can take the place of `grade ℕ ⊤` if all grades are at most `m` and the
maximal elements of `α` have grade `m`. In a finite order the first condition follows from the
second, by `TauCeti.grade_le_of_forall_isMax`.

## Main definitions

* `OrderDual.gradeMinOrderOfIsMax`: the grading of `αᵒᵈ` by `m - grade ℕ a`.
* `OrderDual.gradeMinOrderNat`: for `α` with a greatest element, the grading of `αᵒᵈ` by the corank.

## Main results

* `OrderDual.grade_toDual_eq_sub`: the grade of an element in the dual.
* `OrderDual.grade_top`: if a bounded order is graded with its least element in grade zero, then its
  greatest element and that of its dual have the same grade.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, Cambridge University Press,
  2012, §3.2, pp. 283–284 (the dual of a poset).
* For finite posets in which all maximal chains have the same number of elements, the corresponding
  statements are `EnumerativeCombinatorics.IsGradedOfRank.orderDual` and
  `EnumerativeCombinatorics.IsGradedOfRank.posetRank_toDual` in
  `EnumerativeCombinatorics/Poset/Lattice/Basic.lean` of
  [AxiomMath/EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics) by
  Colin Defant, commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa` (Apache-2.0).
-/

public section

namespace OrderDual

variable {α : Type*}

/-- If all grades of an order graded by `ℕ` are at most `m`, and its maximal elements have grade
`m`, then the dual is graded by `m - grade ℕ a`. -/
@[instance_reducible]
def gradeMinOrderOfIsMax [Preorder α] [GradeOrder ℕ α] (m : ℕ) (hle : ∀ a : α, grade ℕ a ≤ m)
    (hm : ∀ a : α, IsMax a → grade ℕ a = m) : GradeMinOrder ℕ αᵒᵈ where
  grade a := m - grade ℕ (ofDual a)
  grade_strictMono a b h := by
    have hlt : grade ℕ (ofDual b) < grade ℕ (ofDual a) := grade_strictMono (ofDual_lt_ofDual.2 h)
    exact Nat.sub_lt_sub_left (hlt.trans_le (hle _)) hlt
  covBy_grade a b h := by
    have hab := (ofDual_covBy_ofDual_iff.2 h).grade_eq_add_one
    have ha := hle (ofDual a)
    rw [Nat.covBy_iff_add_one_eq]
    omega
  isMin_grade a h := by simp [hm _ (isMax_ofDual_iff.2 h)]

/-- The grade function of `OrderDual.gradeMinOrderOfIsMax m hle hm` is `m - grade ℕ a`. -/
theorem grade_gradeMinOrderOfIsMax [Preorder α] [GradeOrder ℕ α] (m : ℕ)
    (hle : ∀ a : α, grade ℕ a ≤ m) (hm : ∀ a : α, IsMax a → grade ℕ a = m) (a : α) :
    @grade ℕ _ _ _ (gradeMinOrderOfIsMax m hle hm).toGradeOrder (toDual a) = m - grade ℕ a := (rfl)

/-- The dual of an order graded by `ℕ` with a greatest element is graded by
`grade ℕ ⊤ - grade ℕ a`. -/
instance gradeMinOrderNat [PartialOrder α] [OrderTop α] [GradeOrder ℕ α] : GradeMinOrder ℕ αᵒᵈ :=
  gradeMinOrderOfIsMax (grade ℕ (⊤ : α)) (fun _ ↦ grade_mono le_top) fun _ h ↦ by rw [h.eq_top]

/-- The grade of an element in the dual is its corank. -/
@[simp]
theorem grade_toDual_eq_sub [PartialOrder α] [OrderTop α] [GradeOrder ℕ α] (a : α) :
    grade ℕ (toDual a) = grade ℕ (⊤ : α) - grade ℕ a := (rfl)

/-- If a bounded order is graded by `ℕ` with its least element in grade zero, then its greatest
element and that of its dual have the same grade. -/
@[simp]
protected theorem grade_top [PartialOrder α] [BoundedOrder α] [GradeMinOrder ℕ α] :
    grade ℕ (⊤ : αᵒᵈ) = grade ℕ (⊤ : α) := by
  rw [← toDual_bot, grade_toDual_eq_sub, grade_bot, Nat.bot_eq_zero, Nat.sub_zero]

end OrderDual
