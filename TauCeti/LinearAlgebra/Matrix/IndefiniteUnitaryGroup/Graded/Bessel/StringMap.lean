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
(`TauCeti.stringMap_apply_eq_zero_of_ne`). For `g` in the Bessel group of the source and `δ`
in the Bessel group of the target (for any constant), the matrix `δ T g - T` has degree at
least `0`: its entry `(k, l)` vanishes whenever the grade of `k` is less than that of `l`. So
twisting the string map by elements of the two Bessel groups changes it only by terms that do
not lower the grade.

The proofs use the facts about the columns of an element of the Bessel group from
`TauCeti/LinearAlgebra/Matrix/IndefiniteUnitaryGroup/Graded/Bessel/Group.lean`. In particular,
in a column indexed by `X` of an element `g` of the Bessel group, `J g` vanishes along the
string vectors of grade `≥ 0`, where `J` is the graded Gram matrix
(`TauCeti.gradedGram_mul_apply_inr_inl_eq_zero_of_mem_gradedBesselGroup`); this shows that the
component along the middle vector of an odd string, of norm `-N`, is killed by `N`, with no
assumption on `N`.

## Main results

* `TauCeti.stringMap_mul_sub_one_apply_eq_zero_of_mem_gradedBesselGroup`: `T (g - 1)` has
  degree at least `0`.
* `TauCeti.mul_stringMap_mul_sub_stringMap_apply_eq_zero`: `δ T g - T` has degree at least `0`.
* `Matrix.Grading.mul_stringMap_mul_sub_stringMap_apply_eq_zero`: the same for the string map of
  two gradings and isometries whose images in the gradings lie in the Bessel groups.
* `Matrix.Grading.mul_map_stringMap_apply_of_raisesDegree`: a matrix that differs from the identity
  by one raising the grade by at least `2`, as the elements of the Bessel group of the target in
  the second step of its unipotent filtration do, fixes the entries of degree at most `0` of the
  string map.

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

/-- **Twisting the string map of two gradings by Bessel elements.** Let `Y` and `Y'` grade `J`
and `J'` with strings of lengths `s + 1` and `s` and the same constants, and let `γ` and `δ` be
isometries of `J` and `J'` whose images in the gradings lie in the Bessel groups. Then
`δ T γ - T`, for the string map `T`, has degree at least `0`: its entry `(i, j)` vanishes whenever
the grade of `i` is less than that of `j`. -/
theorem _root_.Matrix.Grading.mul_stringMap_mul_sub_stringMap_apply_eq_zero {ι ι' : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] {J : Matrix ι ι R}
    {J' : Matrix ι' ι' R} {c : R} (Y : J.Grading X (s + 1) N c) (Y' : J'.Grading X' s N c)
    {γ : unitaryGroupOf J} (hγ : Y.unitaryGroupEquiv γ ∈ gradedBesselGroup X (s + 1) N)
    {δ : unitaryGroupOf J'} (hδ : Y'.unitaryGroupEquiv δ ∈ gradedBesselGroup X' s N) {i : ι'}
    {j : ι} (hij : Y'.grade i < Y.grade j) :
    (((δ : GL ι' R) : Matrix ι' ι' R) * Y.stringMap Y' * ((γ : GL ι R) : Matrix ι ι R) -
      Y.stringMap Y') i j = 0 := by
  -- Read everything along the identifications of the two gradings.
  have hγ' : ((γ : GL ι R) : Matrix ι ι R) =
      ((Y.unitaryGroupEquiv γ : GL (X ⊕ Fin (s + 1)) R) :
        Matrix (X ⊕ Fin (s + 1)) (X ⊕ Fin (s + 1)) R).submatrix Y.indexEquiv Y.indexEquiv := by
    simp [Matrix.Grading.coe_unitaryGroupEquiv]
  have hδ' : ((δ : GL ι' R) : Matrix ι' ι' R) =
      ((Y'.unitaryGroupEquiv δ : GL (X' ⊕ Fin s) R) :
        Matrix (X' ⊕ Fin s) (X' ⊕ Fin s) R).submatrix Y'.indexEquiv Y'.indexEquiv := by
    simp [Matrix.Grading.coe_unitaryGroupEquiv]
  rw [hγ', hδ', Matrix.Grading.stringMap_def, submatrix_mul_equiv, submatrix_mul_equiv,
    Matrix.sub_apply, submatrix_apply, submatrix_apply, ← Matrix.sub_apply]
  exact TauCeti.mul_stringMap_mul_sub_stringMap_apply_eq_zero c hγ hδ
    (by simpa [Matrix.Grading.grade_def] using hij)

omit [Fintype X] [Fintype X'] in
/-- **The string map up to matrices raising the grade by two.** Let `Y` and `Y'` grade `J` and `J'`
with strings of lengths `s + 1` and `s` and the same constants, and let `T` be the image of the
string map under a ring homomorphism `f`. The string map lowers the grade by exactly one, so a
matrix `M` with `M - 1` raising the grade of `Y'` by at least `2` fixes the entries of `T` of degree
at most `0`: `(M T) i j = T i j` whenever the grade of `i` is at most that of `j`. -/
theorem _root_.Matrix.Grading.mul_map_stringMap_apply_of_raisesDegree {A B : Type*} [Ring A]
    [Ring B] {ι ι' : Type*} [Fintype ι'] [DecidableEq ι'] {J : Matrix ι ι A} {J' : Matrix ι' ι' A}
    {N c : A} (Y : J.Grading X (s + 1) N c) (Y' : J'.Grading X' s N c) (f : A →+* B)
    {M : Matrix ι' ι' B} (hM : RaisesDegree Y'.grade 2 (M - 1)) {i : ι'} {j : ι}
    (hij : Y'.grade i ≤ Y.grade j) :
    (M * (Y.stringMap Y').map f) i j = f (Y.stringMap Y' i j) := by
  have hsub : ((M - 1) * (Y.stringMap Y').map f : Matrix ι' ι B) i j = 0 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases hl : Y'.grade l = Y.grade j - 1
    · rw [hM.apply_eq_zero (by omega), zero_mul]
    · rw [map_apply, Y.stringMap_apply_eq_zero_of_ne Y' hl, map_zero, mul_zero]
  rwa [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, sub_eq_zero, map_apply] at hsub

end TauCeti
