/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.BesselGroup

/-!
# The string map up to elements of the Bessel groups

Let `T = TauCeti.stringMap X X' s N c` be the string map from the graded space `X ⊕ Fin (s + 1)`
to the graded space `X' ⊕ Fin s`, which lowers the grade by exactly one
(`TauCeti.stringMap_apply_eq_zero_of_ne`). For `g` in the Bessel group of the source and `δ`
in the Bessel group of the target (for any constant), the matrix `δ T g - T` has degree at
least `0`: its entry `(k, l)` vanishes whenever the grade of `k` is less than that of `l`. So
twisting the string map by elements of the two Bessel groups changes it only by terms that do
not lower the grade.

On the way, the string columns of an element of the Bessel group agree with the identity in
every row of grade at most their own, every element of the Bessel group raises the grade by
at least `0`, and in a column indexed by `X` of an element `g` of the Bessel group, `J g`
vanishes along the string vectors of grade `≥ 0`, where `J` is the graded Gram matrix. The last
fact shows that the component along the middle vector of an odd string, of norm `-N`, is
killed by `N`, with no assumption on `N`.

## Main results

* `TauCeti.apply_inr_eq_one_apply_of_mem_gradedBesselGroup`: the string columns of an element
  of the Bessel group agree with the identity in every row of grade at most their own.
* `TauCeti.raisesDegree_of_mem_gradedBesselGroup`: an element of the Bessel group raises the
  grade by at least `0`.
* `TauCeti.gradedGram_mul_apply_inr_inl_eq_zero_of_mem_gradedBesselGroup`: the columns of `J g`
  indexed by `X` vanish along the string vectors of grade `≥ 0`.
* `TauCeti.stringMap_mul_sub_one_apply_eq_zero_of_mem_gradedBesselGroup`: `T (g - 1)` has
  degree at least `0`.
* `TauCeti.mul_stringMap_mul_sub_stringMap_apply_eq_zero`: `δ T g - T` has degree at least `0`.

## References

* `leanprover-community/riemann-hypothesis` at `bc0e48a9c6`, file
  `src/Lib/Weil/Periods/Grading.lean` (declarations `New.Grading.mem_besselGroup_iff`,
  `New.Grading.hasDegreeGe_zero_of_mem_besselGroup` and
  `New.Grading.hasDegreeGe_zero_mul_stringMap_mul_sub`); Apache 2.0, descending from
  `lsernau/grh-lean`. The statements follow these declarations, with the Bessel groups of
  `TauCeti.gradedBesselGroup` in place of the Bessel groups of a grading of an adelic space.
-/

public section

open Matrix

namespace TauCeti

variable {R : Type*} [CommRing R] [StarRing R] {X X' : Type*} [Fintype X] [DecidableEq X]
  [Fintype X'] [DecidableEq X'] {s : ℕ} {N : R}

/-- The string columns of an element `g` of the Bessel group agree with the identity in every
row of grade at most their own. -/
theorem apply_inr_eq_one_apply_of_mem_gradedBesselGroup
    {g : unitaryGroupOf (gradedGram X s N)} (hg : g ∈ gradedBesselGroup X s N)
    {i : X ⊕ Fin s} {b : Fin s} (hib : gradedGrade X s i ≤ gradedGrade X s (.inr b)) :
    ((g : GL (X ⊕ Fin s) R) : Matrix (X ⊕ Fin s) (X ⊕ Fin s) R) i (.inr b) =
      (1 : Matrix (X ⊕ Fin s) (X ⊕ Fin s) R) i (.inr b) := by
  rcases le_or_gt 0 (gradedGrade X s (.inr b)) with hb | hb
  · exact mem_gradedBesselGroup_iff.mp hg i b hb hib
  · obtain x | a := i
    · rw [gradedGrade_inl] at hib
      omega
    · exact apply_inr_inr_eq_one_apply_of_mem_gradedBesselGroup hg hib

/-- An element of the Bessel group raises the grade by at least `0`: its entry `(i, k)` vanishes
whenever the grade of `i` is less than that of `k`. -/
theorem raisesDegree_of_mem_gradedBesselGroup
    {g : unitaryGroupOf (gradedGram X s N)} (hg : g ∈ gradedBesselGroup X s N) :
    RaisesDegree (gradedGrade X s) 0
      ((g : GL (X ⊕ Fin s) R) : Matrix (X ⊕ Fin s) (X ⊕ Fin s) R) := by
  refine raisesDegree_iff.2 fun i k hik ↦ ?_
  by_contra hlt
  rw [add_zero, not_le] at hlt
  obtain y | b := k
  · obtain x | a := i
    · rw [gradedGrade_inl, gradedGrade_inl] at hlt
      omega
    · exact hik (apply_inr_inl_eq_zero_of_mem_gradedBesselGroup hg y (by simpa using hlt))
  · rw [apply_inr_eq_one_apply_of_mem_gradedBesselGroup hg hlt.le,
      one_apply_ne (fun h ↦ by rw [h] at hlt; omega)] at hik
    exact hik rfl

/-- In a column indexed by `X` of an element `g` of the Bessel group, the component of `J g`
along a string vector of grade `≥ 0` vanishes, where `J` is the graded Gram matrix. -/
theorem gradedGram_mul_apply_inr_inl_eq_zero_of_mem_gradedBesselGroup
    {g : unitaryGroupOf (gradedGram X s N)} (hg : g ∈ gradedBesselGroup X s N) (x : X)
    {b : Fin s} (hb : 0 ≤ gradedGrade X s (.inr b)) :
    (gradedGram X s N * ((g : GL (X ⊕ Fin s) R) : Matrix (X ⊕ Fin s) (X ⊕ Fin s) R))
      (.inr b) (.inl x) = 0 := by
  -- The entry `(e_b, x)` of `gᴴ J g = J`: the column `e_b` of `g` agrees with the identity up to
  -- grade `grade e_b`, and above it `J g` reads the column `x` of `g` in negative grade.
  have h := congrFun (congrFun (mem_unitaryGroupOf_iff.mp g.property) (.inr b)) (.inl x)
  rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_eq_single (.inr b)] at h
  · simpa [apply_inr_eq_one_apply_of_mem_gradedBesselGroup hg le_rfl] using h
  intro k hk
  rcases le_or_gt (gradedGrade X s k) (gradedGrade X s (.inr b)) with hkb | hkb
  · rw [star_apply, apply_inr_eq_one_apply_of_mem_gradedBesselGroup hg hkb, one_apply_ne hk,
      star_zero, zero_mul]
  obtain y | c := k
  · rw [gradedGrade_inl] at hkb
    omega
  · rw [gradedGram_mul_apply_inr, apply_inr_inl_eq_zero_of_mem_gradedBesselGroup hg x
      (by rw [gradedGrade_inr_rev]; omega), mul_zero, mul_zero]

omit [Fintype X'] [DecidableEq X'] in
/-- Let `T` be the string map from `X ⊕ Fin (s + 1)` to `X' ⊕ Fin s` and `g` an element of the
Bessel group of the source for the constant `N` of `T`. Then `T (g - 1)` has degree at least `0`:
its entry `(k, l)` vanishes whenever the grade of `k` is less than that of `l`. -/
theorem stringMap_mul_sub_one_apply_eq_zero_of_mem_gradedBesselGroup (c : R)
    {g : unitaryGroupOf (gradedGram X (s + 1) N)} (hg : g ∈ gradedBesselGroup X (s + 1) N)
    {k : X' ⊕ Fin s} {l : X ⊕ Fin (s + 1)}
    (hkl : gradedGrade X' s k < gradedGrade X (s + 1) l) :
    (stringMap X X' s N c * (((g : GL (X ⊕ Fin (s + 1)) R) :
      Matrix (X ⊕ Fin (s + 1)) (X ⊕ Fin (s + 1)) R) - 1) :
        Matrix (X' ⊕ Fin s) (X ⊕ Fin (s + 1)) R) k l = 0 := by
  -- The string map sends `e_{b.castSucc}`, one grade above `e'_b`, to a multiple of `e'_b`;
  -- the column `l` of `g - 1` has no component of grade at most that of `l` on the string,
  -- except along the middle vector of grade `0` in a column of `X`, which is killed by `N`.
  obtain x | b := k
  · simp [Matrix.mul_apply]
  have hle : gradedGrade X (s + 1) (.inr b.castSucc) ≤ gradedGrade X (s + 1) l := by
    simp only [gradedGrade_inr, Fin.val_castSucc] at hkl ⊢
    omega
  rw [Matrix.mul_apply, Fintype.sum_eq_single (.inr b.castSucc) fun z hz ↦ by
    obtain y | a := z
    · rw [stringMap_inr_inl, zero_mul]
    · rw [stringMap_inr_inr,
        ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ hz (congrArg Sum.inr h)), zero_mul]]
  obtain y | a := l
  · rw [Matrix.sub_apply, one_apply_ne (by simp), sub_zero]
    rw [gradedGrade_inl] at hle
    rcases hle.lt_or_eq with hlt | heq
    · rw [apply_inr_inl_eq_zero_of_mem_gradedBesselGroup hg y hlt, mul_zero]
    -- The middle vector `e_b` of the odd string of length `s + 1`, of norm `-N`.
    have hmid : b.castSucc.rev = b.castSucc := (gradedGrade_inr_eq_zero_iff.mp heq).symm
    have h' := gradedGram_mul_apply_inr_inl_eq_zero_of_mem_gradedBesselGroup hg y heq.ge
    rw [gradedGram_mul_apply_inr, gradedGram_inr_inr_rev, hmid] at h'
    simp only [↓reduceIte, neg_mul, neg_eq_zero] at h'
    have hs : 2 * (b : ℕ) = s := by
      simp only [gradedGrade_inr, Fin.val_castSucc] at heq
      omega
    simp only [stringMap_inr_inr, stringMapCoeff_def, Fin.val_castSucc, hs,
      show Even s from ⟨b, by omega⟩]
    simp [mul_right_comm N c, h']
  · rw [Matrix.sub_apply, apply_inr_eq_one_apply_of_mem_gradedBesselGroup hg hle, sub_self,
      mul_zero]

/-- Let `T` be the string map from `X ⊕ Fin (s + 1)` to `X' ⊕ Fin s`, `g` an element of the
Bessel group of the source for the constant `N` of `T`, and `δ` one of the target for any
constant. Then `δ T g - T` has degree at least `0`: its entry `(k, l)` vanishes whenever the
grade of `k` is less than that of `l`. -/
theorem mul_stringMap_mul_sub_stringMap_apply_eq_zero (c : R)
    {g : unitaryGroupOf (gradedGram X (s + 1) N)} (hg : g ∈ gradedBesselGroup X (s + 1) N)
    {N' : R} {δ : unitaryGroupOf (gradedGram X' s N')} (hδ : δ ∈ gradedBesselGroup X' s N')
    {k : X' ⊕ Fin s} {l : X ⊕ Fin (s + 1)}
    (hkl : gradedGrade X' s k < gradedGrade X (s + 1) l) :
    (((δ : GL (X' ⊕ Fin s) R) : Matrix (X' ⊕ Fin s) (X' ⊕ Fin s) R) * stringMap X X' s N c *
      ((g : GL (X ⊕ Fin (s + 1)) R) : Matrix (X ⊕ Fin (s + 1)) (X ⊕ Fin (s + 1)) R) -
        stringMap X X' s N c : Matrix (X' ⊕ Fin s) (X ⊕ Fin (s + 1)) R) k l = 0 := by
  -- The string map lowers the grade by exactly one, and the string columns of `δ - 1` vanish in
  -- the rows of grade at most their own.
  have hDT :
      ((((δ : GL (X' ⊕ Fin s) R) : Matrix (X' ⊕ Fin s) (X' ⊕ Fin s) R) - 1) *
        stringMap X X' s N c : Matrix (X' ⊕ Fin s) (X ⊕ Fin (s + 1)) R) k l = 0 := by
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    dsimp only
    by_cases hT : stringMap X X' s N c y l = 0
    · rw [hT, mul_zero]
    have hy := not_not.mp (mt (stringMap_apply_eq_zero_of_ne N c) hT)
    obtain y' | b := y
    · simp at hT
    rw [Matrix.sub_apply, apply_inr_eq_one_apply_of_mem_gradedBesselGroup hδ (by omega), sub_self,
      zero_mul]
  -- `δ T g - T = δ (T (g - 1)) + (δ - 1) T`, and `δ` raises the grade by at least `0`.
  have hδ0 := raisesDegree_of_mem_gradedBesselGroup hδ
  have hTG := fun y : X' ⊕ Fin s ↦
    stringMap_mul_sub_one_apply_eq_zero_of_mem_gradedBesselGroup c hg (k := y) (l := l)
  generalize ((g : GL (X ⊕ Fin (s + 1)) R) : Matrix (X ⊕ Fin (s + 1)) (X ⊕ Fin (s + 1)) R) = G
    at hTG ⊢
  generalize ((δ : GL (X' ⊕ Fin s) R) : Matrix (X' ⊕ Fin s) (X' ⊕ Fin s) R) = D at hDT hδ0 ⊢
  rw [show D * stringMap X X' s N c * G - stringMap X X' s N c =
      D * (stringMap X X' s N c * (G - 1)) + (D - 1) * stringMap X X' s N c by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
    abel, Matrix.add_apply, hDT, add_zero, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun y _ ↦ ?_
  rcases le_or_gt (gradedGrade X' s y) (gradedGrade X' s k) with hy | hy
  · rw [hTG y (by omega), mul_zero]
  · rw [hδ0.apply_eq_zero (by omega), zero_mul]

end TauCeti
