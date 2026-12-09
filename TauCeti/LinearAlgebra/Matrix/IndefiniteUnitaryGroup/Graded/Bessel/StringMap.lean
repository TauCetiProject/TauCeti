/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.Bessel.Group

/-!
# The string map up to elements of the Bessel groups

Let `T = TauCeti.stringMap X X' s N c` be the string map from the graded space `X ⊕ Fin (s + 1)`
to the graded space `X' ⊕ Fin s`, which lowers the grade by exactly one
(`TauCeti.stringMap_apply_eq_zero_of_ne`). For `g` in the Bessel group
`TauCeti.gradedBesselGroup X (s + 1) N` of the source, for the same constant `N` as `T`, and `δ`
in the Bessel group `TauCeti.gradedBesselGroup X' s N'` of the target, for any constant `N'`, the
matrix `δ T g - T` has degree at least `0`: its entry `(k, l)` vanishes whenever the grade of `k`
is less than that of `l`. So twisting the string map by elements of the two Bessel groups changes
it only by terms that do not lower the grade.

No assumption on `N` or `c` is needed. When `s + 1` is odd, the source string has a middle
vector, of norm `-N`. If `s > 0`, the string map sends it to `-N c` times a target string vector,
and the component of a column indexed by `X` of `g` along that middle vector is killed by `N`
(`TauCeti.gradedGram_mul_apply_inr_inl_eq_zero_of_mem_gradedBesselGroup`). If `s = 0`, the
middle vector is the only source string vector, and the string map kills it.

## Main results

* `TauCeti.stringMap_mul_sub_one_apply_eq_zero_of_mem_gradedBesselGroup`: `T (g - 1)` has
  degree at least `0`.
* `TauCeti.mul_stringMap_mul_sub_stringMap_apply_eq_zero`: `δ T g - T` has degree at least `0`.

## References

* `leanprover-community/riemann-hypothesis` at `bc0e48a9c6`, file
  `src/Lib/Weil/Periods/Grading.lean` (declaration
  `New.Grading.hasDegreeGe_zero_mul_stringMap_mul_sub`); Apache 2.0, descending from
  `lsernau/grh-lean`. The statements follow this declaration, with the Bessel groups of
  `TauCeti.gradedBesselGroup` in place of the Bessel groups of a grading of an adelic space.
-/

public section

open Matrix

namespace TauCeti

variable {R : Type*} [CommRing R] [StarRing R] {X X' : Type*} [Fintype X] [DecidableEq X]
  [Fintype X'] [DecidableEq X'] {s : ℕ} {N : R}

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
  rw [← col_apply (stringMap X X' s N c * _), col_mul_eq_mulVec_col, stringMap_mulVec]
  obtain x | b := k
  · rw [Sum.elim_inl, Pi.zero_apply]
  rw [Sum.elim_inr, col_apply]
  have hle : gradedGrade X (s + 1) (.inr b.castSucc) ≤ gradedGrade X (s + 1) l := by
    simp only [gradedGrade_inr, Fin.val_castSucc] at hkl ⊢
    omega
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
    have hEven : Even s := ⟨b, by omega⟩
    simp only [stringMapCoeff_def, hs, hEven]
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
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    by_cases hT : stringMap X X' s N c y l = 0
    · rw [hT, mul_zero]
    have hy := not_not.mp (mt (stringMap_apply_eq_zero_of_ne N c) hT)
    obtain y' | b := y
    · simp at hT
    rw [Matrix.sub_apply, apply_inr_eq_one_apply_of_mem_gradedBesselGroup hδ (by omega), sub_self,
      zero_mul]
  -- Split `δ T g - T` as `δ (T (g - 1)) + (δ - 1) T`.
  have hsplit :
      ((δ : GL (X' ⊕ Fin s) R) : Matrix (X' ⊕ Fin s) (X' ⊕ Fin s) R) * stringMap X X' s N c *
        ((g : GL (X ⊕ Fin (s + 1)) R) : Matrix (X ⊕ Fin (s + 1)) (X ⊕ Fin (s + 1)) R) -
          stringMap X X' s N c =
      ((δ : GL (X' ⊕ Fin s) R) : Matrix (X' ⊕ Fin s) (X' ⊕ Fin s) R) * (stringMap X X' s N c *
        (((g : GL (X ⊕ Fin (s + 1)) R) : Matrix (X ⊕ Fin (s + 1)) (X ⊕ Fin (s + 1)) R) - 1)) +
          (((δ : GL (X' ⊕ Fin s) R) : Matrix (X' ⊕ Fin s) (X' ⊕ Fin s) R) - 1) *
            stringMap X X' s N c := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
    abel
  rw [hsplit, Matrix.add_apply, hDT, add_zero, Matrix.mul_apply]
  -- `δ` raises the grade by at least `0`, and `T (g - 1)` has degree at least `0`.
  refine Finset.sum_eq_zero fun y _ ↦ ?_
  rcases le_or_gt (gradedGrade X' s y) (gradedGrade X' s k) with hy | hy
  · rw [stringMap_mul_sub_one_apply_eq_zero_of_mem_gradedBesselGroup c hg (by omega), mul_zero]
  · rw [(raisesDegree_of_mem_gradedBesselGroup hδ).apply_eq_zero (by omega), zero_mul]

end TauCeti
