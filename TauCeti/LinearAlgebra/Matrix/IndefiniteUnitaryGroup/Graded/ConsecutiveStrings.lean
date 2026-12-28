/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.Grading

/-!
# Gradings with consecutive strings

Let `Y`, `Y′`, `Y′′` be gradings of Gram matrices `J`, `J′`, `J′′` by definite parts `X`, `X′`,
`X₀` and strings of lengths `s`, `s′`, `s′′`, with the same constant `N`, the first two with the
same constant `c`. They have **consecutive strings** when `s` is odd, `s′ = s − 1` and
`s′′ = max(s − 2, 0)`. The string maps of `Y`, `Y′` and of `Y′`, `Y′′` then combine into the
**stacked string map** `(sh*, sh′) : V′ → V⁻ ⊕ V′′`, where `V⁻` is the space of `J` with its form
negated.

## Main definitions

* `TauCeti.HasConsecutiveStrings`: the length conditions `Odd s`, `s′ = s − 1`, `s′′ = s′ − 1`.
* `TauCeti.HasConsecutiveStrings.stackedStringMap`: the stacked string map `(sh*, sh′)`.

## Main results

* `TauCeti.HasConsecutiveStrings.even_grade`: every grade of `V⁻ ⊕ V′′` is even.
* `TauCeti.HasConsecutiveStrings.stackedStringMap_eq_zero`: the stacked string map vanishes for
  `s = 1`.

## Attribution

Adapted from `New.Seesaw.HasConsecutiveStrings` and `New.Seesaw.stackedStringMap` in
`src/New/UpperBound/Seesaw/EdgePairEvaluation.lean` of grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC; also in
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`).
-/

public section

noncomputable section

open Matrix

namespace TauCeti

variable {R ι ι' ι'' X X' X₀ : Type*} [Zero R] [One R] [Neg R]
  [DecidableEq X] [DecidableEq X'] [DecidableEq X₀]
  {J : Matrix ι ι R} {J' : Matrix ι' ι' R} {J'' : Matrix ι'' ι'' R}
  {s s' s'' : ℕ} {N c c'' : R}

/-- Three gradings `Y`, `Y′`, `Y′′` have **consecutive strings** when `Y` has odd string length
`s`, `Y′` has string length `s′ = s − 1`, and `Y′′` has string length `s′′ = s′ − 1` (truncated
subtraction). The first two gradings share the same generic constant `c`. -/
structure HasConsecutiveStrings (Y : J.Grading X s N c) (Y' : J'.Grading X' s' N c)
    (Y'' : J''.Grading X₀ s'' N c'') : Prop where
  /-- The string of `Y` has odd length. -/
  odd_length : Odd s
  /-- The string of `Y′` is one shorter than that of `Y`. -/
  length_middle : s' = s - 1
  /-- The string of `Y′′` is one shorter than that of `Y′`, or both are empty. -/
  length_last : s'' = s' - 1

namespace HasConsecutiveStrings

variable {Y : J.Grading X s N c} {Y' : J'.Grading X' s' N c} {Y'' : J''.Grading X₀ s'' N c''}

/-- The string of `Y` has length `s′ + 1`. -/
theorem length_eq_succ (h : HasConsecutiveStrings Y Y' Y'') : s = s' + 1 := by
  obtain ⟨k, hk⟩ := h.odd_length
  have := h.length_middle
  omega

/-- The middle string has even length. -/
theorem even_length_middle (h : HasConsecutiveStrings Y Y' Y'') : Even s' := by
  obtain ⟨k, hk⟩ := h.odd_length
  exact ⟨k, by have := h.length_middle; omega⟩

/-- The string of `Y` has a middle index. -/
theorem div_two_lt_length (h : HasConsecutiveStrings Y Y' Y'') : s / 2 < s :=
  Nat.div_lt_self h.odd_length.pos one_lt_two

/-- For `s ≠ 1`, the string of `Y′′` has a middle index. -/
theorem div_two_lt_length_last (h : HasConsecutiveStrings Y Y' Y'') (hs : s ≠ 1) :
    s'' / 2 < s'' := by
  obtain ⟨k, hk⟩ := h.odd_length
  have := h.length_middle
  have := h.length_last
  omega

/-- For `s ≠ 1`, the string of `Y′` has an index `s′ / 2 - 1`, that of its vector of grade one. -/
theorem div_two_sub_one_lt_length_middle (h : HasConsecutiveStrings Y Y' Y'') (hs : s ≠ 1) :
    s' / 2 - 1 < s' := by
  obtain ⟨k, hk⟩ := h.odd_length
  have := h.length_middle
  omega

/-- Every basis index of `V⁻ ⊕ V′′` has even grade. -/
theorem even_grade (h : HasConsecutiveStrings Y Y' Y'') (i : ι ⊕ ι'') :
    Even (Sum.elim Y.grade Y''.grade i) := by
  obtain ⟨k, hk⟩ := h.odd_length
  have hm := h.length_middle
  have hl := h.length_last
  rcases i with i | i
  · rw [Sum.elim_inl, Matrix.Grading.grade_def, Function.comp_apply]
    exact even_gradedGrade ⟨k, hk⟩ (Y.indexEquiv i)
  · rcases k with _ | k
    · rcases hi : Y''.indexEquiv i with x | a
      · simp [Matrix.Grading.grade_def, hi]
      · exact (Nat.not_lt_zero _ (show (a : ℕ) < 0 by omega)).elim
    · rw [Sum.elim_inr, Matrix.Grading.grade_def, Function.comp_apply]
      exact even_gradedGrade ⟨k, by omega⟩ (Y''.indexEquiv i)

end HasConsecutiveStrings

/-- The **stacked string map** `(sh*, sh′) : V′ → V⁻ ⊕ V′′` of three consecutive gradings, where
`sh*` is the form adjoint of `Y.stringMap Y′`, and `sh′` is the string map from `V′` to `V′′` for
the constants `N` and `c` of `Y′` when `s′ = s′′ + 1` (and `0` when `s′ = s′′ = 0`). Only the
identification of `Y′′` enters `sh′`: its own constant `c′′` may differ from `c` and is ignored. -/
def HasConsecutiveStrings.stackedStringMap {R : Type*} [CommRing R] [StarRing R]
    [Fintype ι] [DecidableEq ι] [Fintype ι']
    {J : Matrix ι ι R} {J' : Matrix ι' ι' R} {J'' : Matrix ι'' ι'' R}
    {N c c'' : R} {Y : J.Grading X s N c} {Y' : J'.Grading X' s' N c}
    {Y'' : J''.Grading X₀ s'' N c''} (h : HasConsecutiveStrings Y Y' Y'') :
    Matrix (ι ⊕ ι'') ι' R :=
  fromRows
    (formAdjoint J J' ((h.length_eq_succ ▸ Y).stringMap Y'))
    (if hs' : s' = s'' + 1 then
      (hs' ▸ Y').stringMap ⟨Y''.indexEquiv, Y''.gram_eq⟩
    else 0)

@[simp]
theorem HasConsecutiveStrings.stackedStringMap_inl {R : Type*} [CommRing R] [StarRing R]
    [Fintype ι] [DecidableEq ι] [Fintype ι']
    {J : Matrix ι ι R} {J' : Matrix ι' ι' R} {J'' : Matrix ι'' ι'' R}
    {N c c'' : R} {Y : J.Grading X s N c} {Y' : J'.Grading X' s' N c}
    {Y'' : J''.Grading X₀ s'' N c''} (h : HasConsecutiveStrings Y Y' Y'') (i : ι) (l : ι') :
    h.stackedStringMap (.inl i) l =
      formAdjoint J J' ((h.length_eq_succ ▸ Y).stringMap Y') i l :=
  (rfl)

@[simp]
theorem HasConsecutiveStrings.stackedStringMap_inr {R : Type*} [CommRing R] [StarRing R]
    [Fintype ι] [DecidableEq ι] [Fintype ι']
    {J : Matrix ι ι R} {J' : Matrix ι' ι' R} {J'' : Matrix ι'' ι'' R}
    {N c c'' : R} {Y : J.Grading X s N c} {Y' : J'.Grading X' s' N c}
    {Y'' : J''.Grading X₀ s'' N c''} (h : HasConsecutiveStrings Y Y' Y'') (i : ι'') (l : ι') :
    h.stackedStringMap (.inr i) l =
      (if hs' : s' = s'' + 1 then
        (hs' ▸ Y').stringMap ⟨Y''.indexEquiv, Y''.gram_eq⟩
      else 0) i l :=
  (rfl)

/-- For `s = 1` the strings of `Y′` and `Y′′` are empty, and the stacked string map vanishes. -/
theorem HasConsecutiveStrings.stackedStringMap_eq_zero {R : Type*} [CommRing R] [StarRing R]
    [Fintype ι] [DecidableEq ι] [Fintype ι']
    {J : Matrix ι ι R} {J' : Matrix ι' ι' R} {J'' : Matrix ι'' ι'' R}
    {N c c'' : R} {Y : J.Grading X s N c} {Y' : J'.Grading X' s' N c}
    {Y'' : J''.Grading X₀ s'' N c''} (h : HasConsecutiveStrings Y Y' Y'') (hs : s = 1) :
    h.stackedStringMap = 0 := by
  obtain rfl : s' = 0 := by have := h.length_middle; omega
  have hzero (Z : J.Grading X (0 + 1) N c) : Z.stringMap Y' = 0 := by
    ext l i
    rcases hl : Y'.indexEquiv l with y | b
    · simp [Matrix.Grading.stringMap_def, hl]
    · exact b.elim0
  ext (i | i) l
  · rw [stackedStringMap_inl, hzero, formAdjoint_zero]
    rfl
  · rw [stackedStringMap_inr, dite_eq_right (by omega)]
    rfl

end TauCeti
