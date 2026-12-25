/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Grade
public import Mathlib.Order.Sum.Order
import TauCeti.Order.Grade
import TauCeti.Order.Grade.Height
import TauCeti.Order.Sum.Cover

/-!
# Gradings of disjoint and ordinal sums

The disjoint sum `α ⊕ β` of two graded orders is graded by the grades of the summands. The grades
may lie in any preorder.

In the ordinal sum `α ⊕ₗ β` every element of `α` lies below every element of `β`, and a minimal
element of `β` covers every maximal element of `α`. Let `α` and `β` be graded by `ℕ` with minimal
elements in grade zero. If `β` is nonempty and `α ⊕ₗ β` has such a grading, then the maximal
elements of `α` have the same grade `m`, by `Sum.Lex.grade_inr`. Conversely, suppose that `α` is
nonempty and has no infinite ascending chain, for instance because it is finite, and that its
maximal elements have the same grade `m`. Then `α ⊕ₗ β` is graded by the grade of `α` on `α`, and by
`m + 1` plus the grade of `β` on `β`.

As a natural-number grading with minimal elements in grade zero is unique, the grades of the
elements of `α ⊕ₗ β` are described for an arbitrary such grading.

## Main definitions

* `Sum.gradeOrder`, `Sum.gradeMinOrder`: the grading of a disjoint sum.
* `Sum.Lex.gradeMinOrder`: the grading of an ordinal sum `α ⊕ₗ β` in which the maximal elements of
  `α` have the same grade.

## Main results

* `Sum.Lex.grade_inl`: if `α` and `α ⊕ₗ β` are graded by `ℕ` with minimal elements in grade zero,
  then the elements of `α` keep their grade in `α ⊕ₗ β`.
* `Sum.Lex.grade_inr`: if `α`, `β` and `α ⊕ₗ β` are graded by `ℕ` with minimal elements in grade
  zero and `a` is a maximal element of `α`, then the grade of an element of `β` goes up by
  `grade ℕ a + 1` in `α ⊕ₗ β`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, Cambridge University Press,
  2012, §3.2 (the disjoint and the ordinal sum).
-/

public section

namespace Sum

variable {α β : Type*} [Preorder α] [Preorder β]

section Disjoint

variable {𝕆 : Type*} [Preorder 𝕆]

/-- A disjoint sum of graded orders is graded by the grades of the summands. -/
instance gradeOrder [GradeOrder 𝕆 α] [GradeOrder 𝕆 β] : GradeOrder 𝕆 (α ⊕ β) where
  grade := Sum.elim (grade 𝕆) (grade 𝕆)
  grade_strictMono := by
    rintro (a | a) (b | b) h
    · exact grade_strictMono (inl_lt_inl_iff.1 h)
    · exact absurd h not_inl_lt_inr
    · exact absurd h not_inr_lt_inl
    · exact grade_strictMono (inr_lt_inr_iff.1 h)
  covBy_grade := by
    rintro (a | a) (b | b) h
    · exact (inl_covBy_inl_iff.1 h).grade 𝕆
    · exact absurd h not_inl_covBy_inr
    · exact absurd h not_inr_covBy_inl
    · exact (inr_covBy_inr_iff.1 h).grade 𝕆

/-- The elements of the left summand keep their grade in a disjoint sum. -/
@[simp]
theorem grade_inl [GradeOrder 𝕆 α] [GradeOrder 𝕆 β] (a : α) :
    grade 𝕆 (inl a : α ⊕ β) = grade 𝕆 a := (rfl)

/-- The elements of the right summand keep their grade in a disjoint sum. -/
@[simp]
theorem grade_inr [GradeOrder 𝕆 α] [GradeOrder 𝕆 β] (b : β) :
    grade 𝕆 (inr b : α ⊕ β) = grade 𝕆 b := (rfl)

/-- In a disjoint sum, minimal elements have minimal grade if they do in both summands. -/
instance gradeMinOrder [GradeMinOrder 𝕆 α] [GradeMinOrder 𝕆 β] : GradeMinOrder 𝕆 (α ⊕ β) where
  toGradeOrder := Sum.gradeOrder
  isMin_grade := by
    rintro (a | b) h
    · exact (isMin_inl_iff.1 h).grade 𝕆
    · exact (isMin_inr_iff.1 h).grade 𝕆

end Disjoint

namespace Lex

variable [GradeMinOrder ℕ α] [GradeMinOrder ℕ β]

/-- The grading of the ordinal sum `α ⊕ₗ β`, where `α` is nonempty without infinite ascending
chains, for instance finite, and the maximal elements of `α` all have grade `m`: the elements of `α`
keep their grade, and the grade of an element of `β` is `m + 1` plus its grade in `β`. -/
@[instance_reducible]
def gradeMinOrder [Nonempty α] [WellFoundedGT α] (m : ℕ)
    (hm : ∀ a : α, IsMax a → grade ℕ a = m) : GradeMinOrder ℕ (α ⊕ₗ β) where
  grade x := Sum.elim (grade ℕ) (fun b ↦ m + 1 + grade ℕ b) (ofLex x)
  grade_strictMono x y h := by
    obtain ⟨a | a, rfl⟩ := toLex.surjective x <;> obtain ⟨b | b, rfl⟩ := toLex.surjective y
    · exact grade_strictMono (inl_lt_inl_iff.1 h)
    · have ham := TauCeti.grade_le_of_forall_isMax (fun c hc ↦ (hm c hc).le) a
      simp only [ofLex_toLex, elim_inl, elim_inr]
      omega
    · exact absurd h not_inr_lt_inl
    · simpa using grade_strictMono (𝕆 := ℕ) (inr_lt_inr_iff.1 h)
  covBy_grade x y h := by
    rw [Nat.covBy_iff_add_one_eq]
    obtain ⟨a | a, rfl⟩ := toLex.surjective x <;> obtain ⟨b | b, rfl⟩ := toLex.surjective y
    · exact (inl_covBy_inl_iff.1 h).grade_eq_add_one.symm
    · obtain ⟨ha, hb⟩ := inl_covBy_inr_iff.1 h
      simp [hm a ha, isMin_iff_eq_bot.1 (hb.grade ℕ)]
    · exact absurd h not_inr_covBy_inl
    · simp [(inr_covBy_inr_iff.1 h).grade_eq_add_one, add_assoc]
  isMin_grade x h := by
    obtain ⟨a | b, rfl⟩ := toLex.surjective x
    · exact (isMin_inl_iff.1 h).grade ℕ
    · exact absurd (isMin_inr_iff.1 h).1 (not_isEmpty_of_nonempty α)

/-- The grade function of `Sum.Lex.gradeMinOrder m hm` is the grade of `α` on `α` and `m + 1` plus
the grade of `β` on `β`. -/
@[simp]
theorem grade_gradeMinOrder [Nonempty α] [WellFoundedGT α] (m : ℕ)
    (hm : ∀ a : α, IsMax a → grade ℕ a = m) (x : α ⊕ₗ β) :
    @grade ℕ _ _ _ (gradeMinOrder (β := β) m hm).toGradeOrder x =
      Sum.elim (grade ℕ) (fun b ↦ m + 1 + grade ℕ b) (ofLex x) := (rfl)

variable [GradeMinOrder ℕ (α ⊕ₗ β)]

omit [GradeMinOrder ℕ β] in
/-- Let `α` and the ordinal sum `α ⊕ₗ β` be graded by `ℕ` with minimal elements in grade zero. Then
the elements of `α` keep their grade in `α ⊕ₗ β`. -/
@[simp]
theorem grade_inl (a : α) : grade ℕ (toLex (inl a : α ⊕ β)) = grade ℕ a :=
  GradeMinOrder.grade_eq_grade
    (.liftRight (fun a : α ↦ toLex (inl a : α ⊕ β)) inl_strictMono
      (fun _ _ ↦ inl_covBy_inl_iff.2) fun _ ↦ isMin_inl_iff.2) _ a

/-- Let `α`, `β` and the ordinal sum `α ⊕ₗ β` be graded by `ℕ` with minimal elements in grade zero,
and let `a` be a maximal element of `α`. Then the grade in `α ⊕ₗ β` of an element of `β` is its
grade in `β` plus `grade ℕ a + 1`. -/
theorem grade_inr {a : α} (ha : IsMax a) (b : β) :
    grade ℕ (toLex (inr b : α ⊕ β)) = grade ℕ a + 1 + grade ℕ b := by
  have hlt (b : β) : grade ℕ a < grade ℕ (toLex (inr b : α ⊕ β)) := by
    simpa using grade_strictMono (𝕆 := ℕ) (inl_lt_inr a b)
  -- subtracting `grade ℕ a + 1` from the grades of the ordinal sum gives a grading of `β`
  have hg : grade ℕ (toLex (inr b : α ⊕ β)) - (grade ℕ a + 1) = grade ℕ b :=
    GradeMinOrder.grade_eq_grade
      { grade := fun b ↦ grade ℕ (toLex (inr b : α ⊕ β)) - (grade ℕ a + 1)
        grade_strictMono := fun b c h ↦
          Nat.sub_lt_sub_right (hlt b) (grade_strictMono (inr_lt_inr_iff.2 h))
        covBy_grade := fun b c h ↦ by
          have hbc := (inr_covBy_inr_iff (α := α).2 h).grade_eq_add_one
          have hb := hlt b
          rw [Nat.covBy_iff_add_one_eq]
          omega
        isMin_grade := fun b h ↦ by
          have hab := (inl_covBy_inr_iff.2 ⟨ha, h⟩).grade_eq_add_one
          rw [grade_inl] at hab
          simp [hab] } _ b
  have hb := hlt b
  omega

end Lex

end Sum
