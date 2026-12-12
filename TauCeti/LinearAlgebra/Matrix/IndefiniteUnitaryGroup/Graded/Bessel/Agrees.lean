/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.Bessel.StringMap

/-!
# Maps that agree with the string map, and twists by the Bessel groups

Let `T = TauCeti.stringMap X X' s N c` be the string map from the graded space `X ⊕ Fin (s + 1)`
to the graded space `X' ⊕ Fin s`. A matrix `w` of the same shape **agrees with the string map**
(`TauCeti.AgreesWithStringMap`) if `w k l = T k l` whenever the grade of `l` is positive and the
grade of `k` is less than that of `l`.

Twisting by the Bessel groups of the source and the target preserves agreement with `T`. The
main result characterizes the twists of the target that do: for `w` agreeing with `T` and `γ` in
the Bessel group of the source, for the constant `N` of `T`, the isometries `δ` of the graded Gram
matrix of the target, for any constant, such that `δ w γ` still agrees with `T` are exactly the
elements of the Bessel group of the target, provided `c` is a unit when `s` is odd.

## Main definitions

* `TauCeti.AgreesWithStringMap X X' s N c w`: `w` agrees with the string map at the entries of
  negative degree in a column of positive grade.

## Main results

* `TauCeti.gradedGrade_inr_castSucc`, `TauCeti.isUnit_stringMapCoeff_castSucc`: the source basis
  vector `e_b` lies one grade above the target one `e'_b`, and for `e'_b` of nonnegative grade the
  string map sends `e_b` to a unit multiple of `e'_b`.
* `TauCeti.AgreesWithStringMap.mul_mul_apply`: for `D` and `G` raising the grade by at least `0`,
  `D w G` agrees with `D T G` at those entries.
* `TauCeti.AgreesWithStringMap.mul_mul`: twisting by elements of the two Bessel groups preserves
  agreement with the string map.
* `TauCeti.agreesWithStringMap_mul_mul_iff`: for `c` a unit when `s` is odd and `γ` in the
  Bessel group of the source, `δ w γ` agrees with the string map if and only if `δ` lies in the
  Bessel group of the target.

## References

* Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
  `grh/src/Lib/Weil/Periods/BesselIntegral.lean`, declarations
  `New.Grading.agreesWithStringMap_mul_iff` and `New.Grading.exists_gradeOf_succ_isUnit_stringMap`
  (the grade and unit facts of the latter are `TauCeti.gradedGrade_inr_castSucc` and
  `TauCeti.isUnit_stringMapCoeff_castSucc` here), and file
  `grh/src/Lib/Weil/Periods/Grading.lean`, declaration `New.Grading.AgreesWithStringMap`. The
  statements follow these declarations, for matrices over a commutative ring with involution in
  place of adelic matrices in rational coordinates of a grading; the unit hypothesis on `c`, needed
  only for odd `s`, replaces the invertibility of the constants of a grading.
-/

public section

open Matrix

namespace TauCeti

section Ring

variable {R : Type*} [Ring R] {X X' : Type*} {s : ℕ} {N c : R}

variable (X X' s N c) in
/-- A matrix `w` from `X ⊕ Fin (s + 1)` to `X' ⊕ Fin s` **agrees with the string map** if
`w k l = stringMap X X' s N c k l` whenever the grade of `l` is positive and the grade of `k` is
less than that of `l`. -/
def AgreesWithStringMap (w : Matrix (X' ⊕ Fin s) (X ⊕ Fin (s + 1)) R) : Prop :=
  ∀ k l, 0 < gradedGrade X (s + 1) l → gradedGrade X' s k < gradedGrade X (s + 1) l →
    w k l = stringMap X X' s N c k l

/-- The defining property of `TauCeti.AgreesWithStringMap`. -/
theorem agreesWithStringMap_iff {w : Matrix (X' ⊕ Fin s) (X ⊕ Fin (s + 1)) R} :
    AgreesWithStringMap X X' s N c w ↔ ∀ k l, 0 < gradedGrade X (s + 1) l →
      gradedGrade X' s k < gradedGrade X (s + 1) l → w k l = stringMap X X' s N c k l :=
  Iff.rfl

/-- The string map agrees with itself. -/
@[simp]
theorem agreesWithStringMap_stringMap :
    AgreesWithStringMap X X' s N c (stringMap X X' s N c) :=
  fun _ _ _ _ ↦ rfl

variable (X X') in
/-- The source basis vector `e_b` of `X ⊕ Fin (s + 1)` lies one grade above the target basis
vector `e'_b` of `X' ⊕ Fin s`. -/
theorem gradedGrade_inr_castSucc (b : Fin s) :
    gradedGrade X (s + 1) (.inr b.castSucc) = gradedGrade X' s (.inr b) + 1 := by
  simp only [gradedGrade_inr, Fin.val_castSucc]
  omega

/-- If `c` is a unit when `s` is odd, the string map sends the source basis vector `e_b`, one grade
above a target basis vector `e'_b` of nonnegative grade, to a unit multiple of `e'_b`. -/
theorem isUnit_stringMapCoeff_castSucc (hc : Odd s → IsUnit c) {b : Fin s}
    (hb : 0 ≤ gradedGrade X' s (.inr b)) : IsUnit (stringMapCoeff s N c (b.castSucc : ℕ)) := by
  -- In nonnegative target grade, `2 b < s`, where the coefficient is `1` or, for odd `s`, `c`.
  have : 2 * (b : ℕ) < s := by simp only [gradedGrade_inr] at hb; omega
  rcases Nat.even_or_odd s with hs | hs
  · simp [stringMapCoeff_def, hs, this]
  · simp [stringMapCoeff_def, Nat.not_even_iff_odd.mpr hs, this, hc hs]

variable [Fintype X] [Fintype X']

/-- If `w` agrees with the string map `T` and `D`, `G` raise the grade by at least `0`, then
`D w G` agrees with `D T G` at every entry `(k, l)` with `l` of positive grade and `k` of grade less
than that of `l`. -/
theorem AgreesWithStringMap.mul_mul_apply {w : Matrix (X' ⊕ Fin s) (X ⊕ Fin (s + 1)) R}
    (hw : AgreesWithStringMap X X' s N c w) {D : Matrix (X' ⊕ Fin s) (X' ⊕ Fin s) R}
    (hD : RaisesDegree (gradedGrade X' s) 0 D) {G : Matrix (X ⊕ Fin (s + 1)) (X ⊕ Fin (s + 1)) R}
    (hG : RaisesDegree (gradedGrade X (s + 1)) 0 G) {k : X' ⊕ Fin s} {l : X ⊕ Fin (s + 1)}
    (hl : 0 < gradedGrade X (s + 1) l) (hkl : gradedGrade X' s k < gradedGrade X (s + 1) l) :
    (D * w * G) k l = (D * stringMap X X' s N c * G) k l := by
  -- Only the columns `z` of `w` of grade at least that of `l` meet `G`, and only the rows `y` of
  -- grade at most that of `k` meet `D`; there `w` agrees with the string map.
  simp only [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rcases lt_or_ge (gradedGrade X (s + 1) z) (gradedGrade X (s + 1) l) with hz | hz
  · rw [hG.apply_eq_zero (by omega), mul_zero, mul_zero]
  congr 1
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rcases lt_or_ge (gradedGrade X' s k) (gradedGrade X' s y) with hy | hy
  · rw [hD.apply_eq_zero (by omega), zero_mul, zero_mul]
  · rw [hw y z (by omega) (by omega)]

end Ring

variable {R : Type*} [CommRing R] [StarRing R] {X X' : Type*} [Fintype X] [DecidableEq X]
  [Fintype X'] [DecidableEq X'] {s : ℕ} {N c : R}

/-- If `w` agrees with the string map, `γ` lies in the Bessel group of the source for the
constant `N` of the string map, and `δ` in the Bessel group of the target for any constant, then
`δ w γ` agrees with the string map. -/
theorem AgreesWithStringMap.mul_mul {w : Matrix (X' ⊕ Fin s) (X ⊕ Fin (s + 1)) R}
    (hw : AgreesWithStringMap X X' s N c w) {γ : unitaryGroupOf (gradedGram X (s + 1) N)}
    (hγ : γ ∈ gradedBesselGroup X (s + 1) N) {N' : R} {δ : unitaryGroupOf (gradedGram X' s N')}
    (hδ : δ ∈ gradedBesselGroup X' s N') :
    AgreesWithStringMap X X' s N c
      (((δ : GL (X' ⊕ Fin s) R) : Matrix (X' ⊕ Fin s) (X' ⊕ Fin s) R) * w *
        ((γ : GL (X ⊕ Fin (s + 1)) R) : Matrix (X ⊕ Fin (s + 1)) (X ⊕ Fin (s + 1)) R)) :=
  fun k l hl hkl ↦ by
    -- Elements of the Bessel groups raise the grade by at least `0`, so `δ w γ` agrees with
    -- `δ T γ`, and `δ T γ - T` has degree at least `0`.
    rw [hw.mul_mul_apply (raisesDegree_of_mem_gradedBesselGroup hδ)
      (raisesDegree_of_mem_gradedBesselGroup hγ) hl hkl, ← sub_eq_zero, ← Matrix.sub_apply]
    exact mul_stringMap_mul_sub_stringMap_apply_eq_zero c hγ hδ hkl

/-- Let `w` agree with the string map from `X ⊕ Fin (s + 1)` to `X' ⊕ Fin s`, where `c` is a unit
if `s` is odd, and let `γ` lie in the Bessel group of the source for the constant `N` of the string
map. For an isometry `δ` of the graded Gram matrix of the target, for any constant, `δ w γ`
agrees with the string map if and only if `δ` lies in the Bessel group of the target. -/
theorem agreesWithStringMap_mul_mul_iff (hc : Odd s → IsUnit c)
    {w : Matrix (X' ⊕ Fin s) (X ⊕ Fin (s + 1)) R} (hw : AgreesWithStringMap X X' s N c w)
    {γ : unitaryGroupOf (gradedGram X (s + 1) N)} (hγ : γ ∈ gradedBesselGroup X (s + 1) N)
    {N' : R} (δ : unitaryGroupOf (gradedGram X' s N')) :
    AgreesWithStringMap X X' s N c
      (((δ : GL (X' ⊕ Fin s) R) : Matrix (X' ⊕ Fin s) (X' ⊕ Fin s) R) * w *
        ((γ : GL (X ⊕ Fin (s + 1)) R) : Matrix (X ⊕ Fin (s + 1)) (X ⊕ Fin (s + 1)) R)) ↔
      δ ∈ gradedBesselGroup X' s N' := by
  refine ⟨fun hδ ↦ ?_, hw.mul_mul hγ⟩
  have h1 : AgreesWithStringMap X X' s N c
      (w * ((γ : GL (X ⊕ Fin (s + 1)) R) : Matrix (X ⊕ Fin (s + 1)) (X ⊕ Fin (s + 1)) R)) := by
    simpa using hw.mul_mul hγ (one_mem (gradedBesselGroup X' s N'))
  rw [mem_gradedBesselGroup_iff]
  intro i b
  -- The entry `(i, e_b)` of `δ - 1` vanishes, by downward induction on the grade of `e_b`: the
  -- entry `(i, e_b)` of `(δ - 1) (w γ)` at the source column `e_b`, one grade above, is `0`, and by
  -- induction it is the entry `(i, e_b)` of `δ - 1` times `T (e_b, e_b)`, which is `1` or `c`.
  induction b using WellFoundedLT.induction generalizing i with
  | _ b ih =>
  intro hb hib
  rw [← sub_eq_zero, ← Matrix.sub_apply]
  -- The column `e_b` of the source, one grade higher, is sent by `T` to a unit times `e_b`.
  have hgr := gradedGrade_inr_castSucc X X' b
  have ha : 0 < gradedGrade X (s + 1) (.inr b.castSucc) := by omega
  have key : ((((δ : GL (X' ⊕ Fin s) R) : Matrix (X' ⊕ Fin s) (X' ⊕ Fin s) R) - 1) *
      (w * ((γ : GL (X ⊕ Fin (s + 1)) R) : Matrix (X ⊕ Fin (s + 1)) (X ⊕ Fin (s + 1)) R)) :
        Matrix (X' ⊕ Fin s) (X ⊕ Fin (s + 1)) R) i (.inr b.castSucc) = 0 := by
    have hia : gradedGrade X' s i < gradedGrade X (s + 1) (.inr b.castSucc) := by omega
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, ← Matrix.mul_assoc, hδ i _ ha hia,
      h1 i _ ha hia, sub_self]
  rw [Matrix.mul_apply, Fintype.sum_eq_single (.inr b)] at key
  · rw [h1 _ _ ha (by omega)] at key
    simp only [stringMap_inr_inr, ↓reduceIte] at key
    exact (isUnit_stringMapCoeff_castSucc hc hb).mul_left_eq_zero.mp key
  -- The rows of higher grade vanish by induction; in the others `w γ` agrees with `T`, which
  -- has a single entry in the column `e_b`.
  intro l hl
  rcases lt_or_ge (gradedGrade X' s (.inr b)) (gradedGrade X' s l) with hlt | hle
  · obtain x | b' := l
    · rw [gradedGrade_inl] at hlt
      omega
    rw [Matrix.sub_apply, ih b' (gradedGrade_inr_lt_iff.mp hlt) i (by omega) (by omega), sub_self,
      zero_mul]
  · rw [h1 l _ ha (by omega)]
    obtain x | b' := l
    · rw [stringMap_inl, mul_zero]
    rw [stringMap_apply_eq_zero_of_ne N c, mul_zero]
    have hbb : (b' : ℕ) ≠ b := fun h ↦ hl (congrArg Sum.inr (Fin.ext h))
    simp only [gradedGrade_inr, Fin.val_castSucc]
    omega

end TauCeti
