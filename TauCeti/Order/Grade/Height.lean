/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Grade
public import Mathlib.Order.KrullDimension
public import TauCeti.Order.Atoms.Finite
public import TauCeti.Order.Catenary

import TauCeti.Order.Grade

/-!
# Gradings by the natural numbers are the height function

Let `P` be a partially ordered set. A function `ρ : P → ℕ` that vanishes on minimal elements and
satisfies `ρ b = ρ a + 1` whenever `a ⋖ b` is a grading of `P`, as soon as `P` is strongly
coatomic (`GradeMinOrder.ofCovBy`). This applies to finite posets and to posets whose principal
ideals are finite; strict monotonicity of `ρ` is a conclusion, not a hypothesis
(`strictMono_of_covBy`).

Conversely a poset has at most one grading by `ℕ` in which minimal elements have grade zero: its
grade function is the height `Order.height`. The grade of a poset graded by `ℕ` also computes the
lengths of intervals: `[a, b]` has Krull dimension `grade ℕ b - grade ℕ a`.

## Main results

* `strictMono_of_covBy`: a function to `ℕ` that rises by one along covers is strictly monotone.
* `GradeMinOrder.ofCovBy`: the grading given by a function that vanishes on minimal elements and
  rises by one along covers.
* `LTSeries.grade_head_add_length_le_grade_last`: along a strict chain the grade rises at least by
  its length.
* `GradeOrder.isCatenary`: a poset graded by `ℕ` is catenary.
* `TauCeti.krullDim_Icc_eq_grade_sub_grade`: the length of the interval `[a, b]` is the difference
  of the grades.
* `TauCeti.grade_eq_height`: the grade is the height.
* `GradeMinOrder.grade_eq_grade`, `GradeMinOrder.subsingleton_nat`: gradings are unique.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §3.1, p. 281.
* F. Ardila, *Algebraic and geometric methods in enumerative combinatorics*,
  [arXiv:1409.2562](https://arxiv.org/abs/1409.2562), §4.1.
* The results are adapted from `EnumerativeCombinatorics/Poset/Graded.lean` by Colin Defant in
  [AxiomMath/EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics),
  commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa` (Apache-2.0), where gradedness is a predicate
  on maximal chains or on heights instead of a `GradeMinOrder` structure.
-/

public section

section OfCovBy

variable {P : Type*} [Preorder P] [IsStronglyCoatomic P]

/-- In a strongly coatomic order, for instance one whose principal ideals are finite, a function
to `ℕ` that rises by one along every cover is strictly monotone. -/
theorem strictMono_of_covBy {ρ : P → ℕ} (hcov : ∀ a b, a ⋖ b → ρ b = ρ a + 1) :
    StrictMono ρ := by
  intro a b hab
  induction hn : ρ b using Nat.strong_induction_on generalizing b with
  | _ n ih =>
    obtain ⟨u, hub, hau⟩ := exists_covBy_le_of_gt hab
    have hu := hcov u b hub
    by_cases hua : u ≤ a
    · -- then `a` is also covered by `b`
      have := hcov a b ⟨hab, fun c hac hcb => hub.2 (hua.trans_lt hac) hcb⟩
      omega
    · have := ih (ρ u) (by omega) (hau.lt_of_not_ge hua) rfl
      omega

/-- The grading of a strongly coatomic order, for instance one whose principal ideals are finite,
by a function that vanishes on minimal elements and rises by one along every cover. -/
abbrev GradeMinOrder.ofCovBy (ρ : P → ℕ) (h0 : ∀ a, IsMin a → ρ a = 0)
    (hcov : ∀ a b, a ⋖ b → ρ b = ρ a + 1) : GradeMinOrder ℕ P where
  grade := ρ
  grade_strictMono := strictMono_of_covBy hcov
  covBy_grade a b h := Nat.covBy_iff_add_one_eq.2 (hcov a b h).symm
  isMin_grade a ha := isMin_iff_eq_bot.2 (h0 a ha)

/-- The grade function of `GradeMinOrder.ofCovBy ρ` is `ρ`. -/
@[simp]
theorem GradeMinOrder.grade_ofCovBy (ρ : P → ℕ) (h0 : ∀ a, IsMin a → ρ a = 0)
    (hcov : ∀ a b, a ⋖ b → ρ b = ρ a + 1) (a : P) :
    @grade ℕ P _ _ (GradeMinOrder.ofCovBy ρ h0 hcov).toGradeOrder a = ρ a := (rfl)

end OfCovBy

/-- Along a strict chain in an order graded by `ℕ`, the grade rises at least by the length of the
chain. -/
theorem LTSeries.grade_head_add_length_le_grade_last {P : Type*} [Preorder P] [GradeOrder ℕ P]
    (p : LTSeries P) : grade ℕ p.head + p.length ≤ grade ℕ p.last := by
  simpa using LTSeries.head_add_length_le_nat (p.map (grade ℕ) grade_strictMono)

/-- An order graded by `ℕ` is catenary: strict chains from `a` to `b` have length at most
`grade ℕ b - grade ℕ a`, and saturated ones have exactly that length. -/
instance GradeOrder.isCatenary {P : Type*} [Preorder P] [GradeOrder ℕ P] :
    TauCeti.Order.IsCatenary P where
  exists_length_le _ b := ⟨grade ℕ b, fun s _ hb => by
    have h := s.grade_head_add_length_le_grade_last
    rw [hb] at h
    omega⟩
  length_eq_of_covBy {s t} h h' := by
    rw [s.length_eq_grade_last_sub_grade_head, t.length_eq_grade_last_sub_grade_head, h, h']

namespace TauCeti

variable {P : Type*} [PartialOrder P]

/-- The length of the interval `[a, b]` of a poset graded by `ℕ` is the difference of the
grades. -/
theorem krullDim_Icc_eq_grade_sub_grade [GradeOrder ℕ P] {a b : P} (hab : a ≤ b) :
    Order.krullDim (Set.Icc a b) = ((grade ℕ b - grade ℕ a : ℕ) : WithBot ℕ∞) := by
  obtain ⟨s, rfl, rfl⟩ := Order.IsCatenary.exists_covBy_series hab
  rw [Order.IsCatenary.krullDim_Icc_eq_length, s.length_eq_grade_last_sub_grade_head]

/-- The grade of an element of a poset graded by `ℕ`, with minimal elements in grade zero, is its
height. -/
theorem grade_eq_height [GradeMinOrder ℕ P] (a : P) : (grade ℕ a : ℕ∞) = Order.height a := by
  apply le_antisymm
  · -- a saturated chain from a minimal element to `a` has length `grade ℕ a`
    obtain ⟨m, hma, hm⟩ := exists_minimal_le_of_wellFoundedLT (fun _ : P => True) a trivial
    have hm0 : grade ℕ m = 0 := isMin_iff_eq_bot.1 ((minimal_true.1 hm).grade ℕ)
    obtain ⟨s, hs, rfl⟩ := Order.IsCatenary.exists_covBy_series hma
    have hlen := s.length_eq_grade_last_sub_grade_head
    rw [hs, hm0, Nat.sub_zero] at hlen
    rw [← hlen]
    exact Order.length_le_height_last (p := s.map ⟨id, fun h => CovBy.lt h⟩)
  · refine Order.height_le fun p hp => ?_
    have h := p.grade_head_add_length_le_grade_last
    rw [hp] at h
    exact_mod_cast (by omega : p.length ≤ grade ℕ a)

end TauCeti

namespace GradeMinOrder

variable {P : Type*} [PartialOrder P]

/-- Two gradings of a poset by `ℕ` with minimal elements in grade zero have the same grade
function. -/
theorem grade_eq_grade (g g' : GradeMinOrder ℕ P) (a : P) :
    @grade ℕ P _ _ g.toGradeOrder a = @grade ℕ P _ _ g'.toGradeOrder a := by
  have h := (@TauCeti.grade_eq_height P _ g a).trans (@TauCeti.grade_eq_height P _ g' a).symm
  exact_mod_cast h

/-- A poset has at most one grading by `ℕ` with minimal elements in grade zero. -/
instance subsingleton_nat : Subsingleton (GradeMinOrder ℕ P) where
  allEq g g' := by
    have h : @grade ℕ P _ _ g.toGradeOrder = @grade ℕ P _ _ g'.toGradeOrder :=
      funext (grade_eq_grade g g')
    rcases g with @⟨⟨f, _, _⟩, _⟩
    rcases g' with @⟨⟨f', _, _⟩, _⟩
    -- the grade function of a structure is its first field by definition
    obtain rfl : f = f' := h
    rfl

end GradeMinOrder
