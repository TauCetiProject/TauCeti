/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.Grade
public import TauCeti.Order.Sum.Cover
import TauCeti.Order.Grade.Height

/-!
# Gradings of disjoint and ordinal sums

The disjoint sum `α ⊕ β` of two graded orders is graded by the gradings of the summands, whatever
the order of grades is (`Sum.gradeOrder`).

The ordinal sum `α ⊕ₗ β`, in which every element of `α` lies below every element of `β`, is graded
by `ℕ` when all maximal elements of `α` have the same grade `m`, every element of `α` lies below a
maximal one, and minimal elements of `β` have grade `0` (`Sum.Lex.gradeOrder`): the grades on `α`
are kept and those on `β` are raised by `m + 1`. The first condition cannot be dropped, since a
minimal element of `β` covers every maximal element of `α`. The second is ensured by
`WellFoundedGT α`, which holds for every finite `α`. If minimal elements of `α` have grade `0` and
`α` is nonempty, then minimal elements of the sum have grade `0` (`Sum.Lex.gradeMinOrder`); for
empty `α` the minimal elements of the sum are those of `β`, whose grade in the sum is `m + 1`.

A grading by `ℕ` with minimal elements in grade `0` is unique, so the grades of the elements of
`α ⊕ₗ β` are also described for an arbitrary such grading (`Sum.Lex.grade_inl_of_gradeMinOrder`,
`Sum.Lex.grade_inr_of_isMax`), without assuming `WellFoundedGT α`. In particular, if `β` is nonempty
and the sum has such a grading, then all maximal elements of `α` have the same grade.

## Main definitions

* `Sum.gradeOrder`, `Sum.gradeMinOrder`, `Sum.gradeMaxOrder`, `Sum.gradeBoundedOrder`: the grading
  of a disjoint sum.
* `Sum.Lex.gradeOrder`, `Sum.Lex.gradeMinOrder`: the grading by `ℕ` of an ordinal sum.

## Main results

* `Sum.Lex.grade_eq_add_of_isMax`: if all maximal elements of `α` have grade `m`, those of `β` have
  grade `n` and `β` is nonempty, then those of the ordinal sum, graded by `Sum.Lex.gradeOrder`, have
  grade `m + 1 + n`.
* `Sum.Lex.grade_inl_of_gradeMinOrder`: if `α` and `α ⊕ₗ β` are graded by `ℕ` with minimal elements
  in grade `0`, then the elements of `α` keep their grade in `α ⊕ₗ β`.
* `Sum.Lex.grade_inr_of_isMax`: if `α`, `β` and `α ⊕ₗ β` are graded by `ℕ` with minimal elements in
  grade `0` and `a` is a maximal element of `α`, then the grade of an element of `β` goes up by
  `grade ℕ a + 1` in `α ⊕ₗ β`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §3.2, pp. 283–284.
-/

public section

namespace Sum

variable {α β : Type*}

section Disjoint

variable {𝕆 : Type*} [Preorder 𝕆] [Preorder α] [Preorder β]

/-- The disjoint sum of two graded orders is graded by the gradings of its summands. -/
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

/-- The grade of an element of the first summand in a disjoint sum is its grade there. -/
@[simp]
theorem grade_inl [GradeOrder 𝕆 α] [GradeOrder 𝕆 β] (a : α) :
    grade 𝕆 (inl a : α ⊕ β) = grade 𝕆 a := (rfl)

/-- The grade of an element of the second summand in a disjoint sum is its grade there. -/
@[simp]
theorem grade_inr [GradeOrder 𝕆 α] [GradeOrder 𝕆 β] (b : β) :
    grade 𝕆 (inr b : α ⊕ β) = grade 𝕆 b := (rfl)

/-- In a disjoint sum, minimal elements have minimal grades if they do in both summands. -/
instance gradeMinOrder [GradeMinOrder 𝕆 α] [GradeMinOrder 𝕆 β] : GradeMinOrder 𝕆 (α ⊕ β) where
  isMin_grade := by
    rintro (a | b) h
    · exact (isMin_inl_iff.1 h).grade 𝕆
    · exact (isMin_inr_iff.1 h).grade 𝕆

/-- In a disjoint sum, maximal elements have maximal grades if they do in both summands. -/
instance gradeMaxOrder [GradeMaxOrder 𝕆 α] [GradeMaxOrder 𝕆 β] : GradeMaxOrder 𝕆 (α ⊕ β) where
  isMax_grade := by
    rintro (a | b) h
    · exact (isMax_inl_iff.1 h).grade 𝕆
    · exact (isMax_inr_iff.1 h).grade 𝕆

/-- In a disjoint sum, minimal and maximal elements have minimal and maximal grades if they do in
both summands. -/
instance gradeBoundedOrder [GradeBoundedOrder 𝕆 α] [GradeBoundedOrder 𝕆 β] :
    GradeBoundedOrder 𝕆 (α ⊕ β) where

end Disjoint

namespace Lex

variable [Preorder α] [Preorder β]

section GradeOrder

variable [WellFoundedGT α] {m : ℕ} [GradeOrder ℕ α] [GradeMinOrder ℕ β]

/-- Suppose that `α` has no infinite strictly increasing sequence, for instance that it is finite,
that every maximal element of `α` has grade `m`, and that minimal elements of `β` have grade `0`.
Then the ordinal sum `α ⊕ₗ β` is graded by the grade of `α` on the first summand and by `m + 1`
plus the grade of `β` on the second. -/
@[instance_reducible]
def gradeOrder (hm : ∀ a : α, IsMax a → grade ℕ a = m) : GradeOrder ℕ (α ⊕ₗ β) where
  grade x := Sum.elim (grade ℕ) (fun b => m + 1 + grade ℕ b) (ofLex x)
  grade_strictMono x y h := by
    obtain ⟨a | b, rfl⟩ := toLex.surjective x <;> obtain ⟨a' | b', rfl⟩ := toLex.surjective y <;>
      simp only [ofLex_toLex, Sum.elim_inl, Sum.elim_inr]
    · exact grade_strictMono (inl_lt_inl_iff.1 h)
    · have := TauCeti.grade_le_of_forall_isMax (fun c hc => (hm c hc).le) a
      omega
    · exact absurd h not_inr_lt_inl
    · exact Nat.add_lt_add_left (grade_strictMono (inr_lt_inr_iff.1 h)) _
  covBy_grade x y h := by
    rw [Nat.covBy_iff_add_one_eq]
    obtain ⟨a | b, rfl⟩ := toLex.surjective x <;> obtain ⟨a' | b', rfl⟩ := toLex.surjective y <;>
      simp only [ofLex_toLex, Sum.elim_inl, Sum.elim_inr]
    · exact (inl_covBy_inl_iff.1 h).grade_eq_add_one.symm
    · obtain ⟨ha, hb⟩ := inl_covBy_inr_iff.1 h
      rw [hm a ha, isMin_iff_eq_bot.1 (hb.grade ℕ), Nat.bot_eq_zero, add_zero]
    · exact absurd h not_inr_covBy_inl
    · rw [(inr_covBy_inr_iff.1 h).grade_eq_add_one, add_assoc]

/-- The grade of an element of the first summand in an ordinal sum is its grade there. -/
@[simp]
theorem grade_inl (hm : ∀ a : α, IsMax a → grade ℕ a = m) (a : α) :
    letI : GradeOrder ℕ (α ⊕ₗ β) := gradeOrder hm
    grade ℕ (toLex (inl a) : α ⊕ₗ β) = grade ℕ a := (rfl)

/-- In an ordinal sum whose first summand has all maximal elements of grade `m`, the grade of an
element of the second summand is `m + 1` plus its grade there. -/
@[simp]
theorem grade_inr (hm : ∀ a : α, IsMax a → grade ℕ a = m) (b : β) :
    letI : GradeOrder ℕ (α ⊕ₗ β) := gradeOrder hm
    grade ℕ (toLex (inr b) : α ⊕ₗ β) = m + 1 + grade ℕ b := (rfl)

/-- If all maximal elements of `α` have grade `m` and all maximal elements of `β` have grade `n`,
where `β` is nonempty, then all maximal elements of the ordinal sum, graded by `Sum.Lex.gradeOrder`,
have grade `m + 1 + n`. -/
theorem grade_eq_add_of_isMax [Nonempty β] {n : ℕ} (hm : ∀ a : α, IsMax a → grade ℕ a = m)
    (hn : ∀ b : β, IsMax b → grade ℕ b = n) {x : α ⊕ₗ β} (hx : IsMax x) :
    letI : GradeOrder ℕ (α ⊕ₗ β) := gradeOrder hm
    grade ℕ x = m + 1 + n := by
  obtain ⟨a | b, rfl⟩ := toLex.surjective x
  · exact absurd (isMax_inl_iff.1 hx).1 (not_isEmpty_of_nonempty β)
  · rw [grade_inr, hn b (isMax_inr_iff.1 hx)]

end GradeOrder

/-- The grading `Sum.Lex.gradeOrder` of the ordinal sum `α ⊕ₗ β` gives minimal elements grade `0` if
`α` is nonempty and its minimal elements have grade `0`. -/
abbrev gradeMinOrder [WellFoundedGT α] [Nonempty α] [GradeMinOrder ℕ α] [GradeMinOrder ℕ β]
    {m : ℕ} (hm : ∀ a : α, IsMax a → grade ℕ a = m) : GradeMinOrder ℕ (α ⊕ₗ β) where
  toGradeOrder := gradeOrder hm
  isMin_grade x hx := by
    obtain ⟨a | b, rfl⟩ := toLex.surjective x
    · exact (isMin_inl_iff.1 hx).grade ℕ
    · exact absurd (isMin_inr_iff.1 hx).1 (not_isEmpty_of_nonempty α)

section Unique

variable [GradeMinOrder ℕ α] [GradeMinOrder ℕ (α ⊕ₗ β)]

/-- Let `α` and the ordinal sum `α ⊕ₗ β` be graded by `ℕ` with minimal elements in grade zero. Then
the elements of `α` keep their grade in `α ⊕ₗ β`. -/
@[simp]
theorem grade_inl_of_gradeMinOrder (a : α) : grade ℕ (toLex (inl a) : α ⊕ₗ β) = grade ℕ a :=
  GradeMinOrder.grade_eq_grade
    (.liftRight (fun a : α ↦ (toLex (inl a) : α ⊕ₗ β)) inl_strictMono
      (fun _ _ ↦ inl_covBy_inl_iff.2) fun _ ↦ isMin_inl_iff.2) _ a

/-- Let `α`, `β` and the ordinal sum `α ⊕ₗ β` be graded by `ℕ` with minimal elements in grade zero,
and let `a` be a maximal element of `α`. Then the grade in `α ⊕ₗ β` of an element of `β` is its
grade in `β` plus `grade ℕ a + 1`. -/
theorem grade_inr_of_isMax [GradeMinOrder ℕ β] {a : α} (ha : IsMax a) (b : β) :
    grade ℕ (toLex (inr b) : α ⊕ₗ β) = grade ℕ a + 1 + grade ℕ b := by
  have hlt (b : β) : grade ℕ a < grade ℕ (toLex (inr b) : α ⊕ₗ β) := by
    simpa using grade_strictMono (𝕆 := ℕ) (inl_lt_inr a b)
  -- subtracting `grade ℕ a + 1` from the grades of the ordinal sum gives a grading of `β`
  have hg : grade ℕ (toLex (inr b) : α ⊕ₗ β) - (grade ℕ a + 1) = grade ℕ b :=
    GradeMinOrder.grade_eq_grade
      { grade := fun b ↦ grade ℕ (toLex (inr b) : α ⊕ₗ β) - (grade ℕ a + 1)
        grade_strictMono := fun b c h ↦
          Nat.sub_lt_sub_right (hlt b) (grade_strictMono (inr_lt_inr_iff.2 h))
        covBy_grade := fun b c h ↦ by
          have hbc := (inr_covBy_inr_iff (α := α).2 h).grade_eq_add_one
          have hb := hlt b
          rw [Nat.covBy_iff_add_one_eq]
          omega
        isMin_grade := fun b h ↦ by
          have hab := (inl_covBy_inr_iff.2 ⟨ha, h⟩).grade_eq_add_one
          rw [grade_inl_of_gradeMinOrder] at hab
          simp [hab] } _ b
  have hb := hlt b
  omega

end Unique

end Lex

end Sum
