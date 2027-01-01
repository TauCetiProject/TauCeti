/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Grade
public import Mathlib.Order.KrullDimension
public import TauCeti.Order.Catenary

import TauCeti.Order.Grade
import TauCeti.Order.Interval.Set.OrdConnected

/-!
# Gradings by the natural numbers are the height function

A preorder has at most one grading by `ℕ` in which minimal elements have grade zero: its grade
function is the height `Order.height`. The grade of a poset graded by `ℕ` also computes the lengths
of intervals: `[a, b]` has Krull dimension `grade ℕ b - grade ℕ a`. The construction of such a
grading from a function that rises by one along covers is `GradeMinOrder.ofCovBy`, in
`TauCeti/Order/Grade.lean`.

## Main results

* `GradeOrder.isCatenary`: an order graded by `ℕ` is catenary.
* `TauCeti.krullDim_Icc_eq_grade_sub_grade`: the length of the interval `[a, b]` is the difference
  of the grades.
* `TauCeti.grade_top_sub_grade_eq_coheight`: in an order with a greatest element, the grade of `⊤`
  minus the grade of `a` is the coheight of `a`.
* `TauCeti.grade_eq_height`: the grade is the height.
* `OrderIso.grade_apply`: an order isomorphism between `ℕ`-graded orders preserves the grade.
* `OrderIso.grade_apply_of_Iic`: an order isomorphism between the principal order ideals of two
  orders preserves the grade.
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

/-- The length of the interval `[a, b]` of a poset graded by `ℕ` is the difference of the grades.

This fails for preorders: any function to `ℕ` grades a preorder in which all elements are
equivalent. -/
theorem krullDim_Icc_eq_grade_sub_grade {P : Type*} [PartialOrder P] [GradeOrder ℕ P]
    {a b : P} (hab : a ≤ b) :
    Order.krullDim (Set.Icc a b) = ((grade ℕ b - grade ℕ a : ℕ) : WithBot ℕ∞) := by
  obtain ⟨s, rfl, rfl⟩ := Order.IsCatenary.exists_covBy_series hab
  rw [Order.IsCatenary.krullDim_Icc_eq_length, s.length_eq_grade_last_sub_grade_head]

/-- In a partial order graded by `ℕ` with a greatest element, the difference between the grade of
`⊤` and the grade of `a` is the coheight of `a`. In particular it does not depend on the grading. -/
theorem grade_top_sub_grade_eq_coheight {P : Type*} [PartialOrder P] [OrderTop P] [GradeOrder ℕ P]
    (a : P) : ((grade ℕ (⊤ : P) - grade ℕ a : ℕ) : ℕ∞) = Order.coheight a := by
  have h := krullDim_Icc_eq_grade_sub_grade (le_top : a ≤ ⊤)
  rw [Set.Icc_top, ← Order.coheight_eq_krullDim_Ici] at h
  exact WithBot.coe_injective (by rw [h, WithBot.coe_natCast])

/-- The grade of an element of an order graded by `ℕ`, with minimal elements in grade zero, is its
height. -/
theorem grade_eq_height {P : Type*} [Preorder P] [GradeMinOrder ℕ P] (a : P) :
    (grade ℕ a : ℕ∞) = Order.height a := by
  apply le_antisymm
  · -- a saturated chain from a minimal element `m < a` to `a` has length `grade ℕ a`
    obtain ⟨m, hma, hm⟩ := exists_minimal_le_of_wellFoundedLT (fun _ : P => True) a trivial
    have hm0 : grade ℕ m = 0 := isMin_iff_eq_bot.1 ((minimal_true.1 hm).grade ℕ)
    by_cases ham : a ≤ m
    · have ha : IsMin a := (minimal_true.1 hm).mono ham
      simp [isMin_iff_eq_bot.1 (ha.grade ℕ)]
    obtain ⟨s, hs, rfl⟩ := Order.IsCatenary.exists_covBy_series_of_lt (hma.lt_of_not_ge ham)
    have hlen := s.length_eq_grade_last_sub_grade_head
    rw [hs, hm0, Nat.sub_zero] at hlen
    rw [← hlen]
    let p : LTSeries P := s.map ⟨id, fun h => CovBy.lt h⟩
    have hp : p.length = s.length := s.map_length _
    have hlast : p.last = s.last := s.last_map _
    rw [← hp, ← hlast]
    exact Order.length_le_height_last
  · simpa only [Order.height_nat] using
      Order.height_le_height_apply_of_strictMono (grade ℕ) grade_strictMono a

end TauCeti

/-- An order isomorphism between two orders graded by `ℕ` whose minimal elements have grade zero
preserves the grade. -/
theorem OrderIso.grade_apply {P Q : Type*} [Preorder P] [GradeMinOrder ℕ P]
    [Preorder Q] [GradeMinOrder ℕ Q] (e : P ≃o Q) (x : P) :
    grade ℕ (e x) = grade ℕ x := by
  have h := (TauCeti.grade_eq_height (e x)).trans
    ((Order.height_orderIso e x).trans (TauCeti.grade_eq_height x).symm)
  exact_mod_cast h

/-- An order isomorphism between two principal order ideals preserves the grade, if both gradings
send minimal elements to zero. -/
theorem OrderIso.grade_apply_of_Iic {P Q : Type*} [Preorder P] [GradeMinOrder ℕ P]
    [Preorder Q] [GradeMinOrder ℕ Q] {a : P} {b : Q} (e : Set.Iic a ≃o Set.Iic b)
    (x : Set.Iic a) : grade ℕ (e x : Q) = grade ℕ (x : P) := by
  have h := (TauCeti.grade_eq_height (e x)).trans
    ((Order.height_orderIso e x).trans (TauCeti.grade_eq_height x).symm)
  exact_mod_cast h

namespace GradeMinOrder

variable {P : Type*} [Preorder P]

/-- Two gradings of an order by `ℕ` with minimal elements in grade zero have the same grade
function. -/
theorem grade_eq_grade (g g' : GradeMinOrder ℕ P) (a : P) :
    @grade ℕ P _ _ g.toGradeOrder a = @grade ℕ P _ _ g'.toGradeOrder a := by
  have h := (@TauCeti.grade_eq_height P _ g a).trans (@TauCeti.grade_eq_height P _ g' a).symm
  exact_mod_cast h

/-- An order has at most one grading by `ℕ` with minimal elements in grade zero. -/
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
