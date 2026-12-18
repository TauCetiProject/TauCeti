/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.F4.ShortRoot.Weyl.Basic
public import Mathlib.GroupTheory.Coxeter.Basic

/-!
# Braid relations for the short-root F₄ Weyl representatives

The pinned Weyl representatives in the twenty-six-dimensional short-root carrier satisfy
all the braid relations of the Bourbaki F₄ diagram, over every commutative ring. These
relations justify changing Weyl words by braid moves when transporting root subgroups.
They do not identify the carrier with the pinned simply connected group scheme.

The proof uses the root matrices and divided squares of
`TauCeti.Algebra.Lie.F4.ShortRoot.Basic`, followed by change of coefficients.

The matrices of the simple Weyl representatives are recorded by the tables
`TauCeti.F4ShortRoot.weylTarget` and `TauCeti.F4ShortRoot.weylCoeff`, and
`TauCeti.F4ShortRoot.coe_simpleWeylPoint_apply` and
`TauCeti.F4ShortRoot.vecMul_coe_simpleWeylPoint` read them over every commutative ring, entry by
entry and row by row.

## References

* R. Steinberg, *Lectures on Chevalley Groups*, §3.
* R. W. Carter, *Simple Groups of Lie Type*, §6.4.
-/

public section

open scoped Matrix

namespace TauCeti.F4ShortRoot

/-- The column `b` of the matrix of the simple Weyl representative `nᵢ` has the entry
`weylCoeff i b` in its row `weylTarget i b`. This is the only nonzero entry of the column, except
in one column of the two-dimensional zero-weight block for each of the two short nodes, where
there is one further entry; see `coe_simpleWeylPoint_apply`. -/
@[expose] def weylTarget : Fin 4 → Fin 26 → Fin 26 := ![
  ![0, 1, 2, 4, 3, 6, 5, 9, 8, 7, 10, 11, 12, 13, 14, 15, 18, 17, 16, 20, 19, 22, 21, 23, 24, 25],
  ![0, 1, 3, 2, 4, 5, 8, 7, 6, 11, 10, 9, 12, 13, 16, 15, 14, 19, 18, 17, 20, 21, 23, 22, 24, 25],
  ![0, 2, 1, 5, 6, 3, 4, 7, 10, 9, 8, 14, 12, 12, 11, 17, 16, 15, 18, 21, 22, 19, 20, 24, 23, 25],
  ![1, 0, 2, 3, 4, 7, 9, 5, 11, 6, 15, 8, 12, 13, 17, 10, 19, 14, 20, 16, 18, 21, 22, 23, 25, 24]]

/-- The sign `weylCoeff i b`, equal to `1` or `-1`, is the entry of the matrix of the simple Weyl
representative `nᵢ` in row `weylTarget i b` of its column `b`; see
`coe_simpleWeylPoint_apply`. -/
@[expose] def weylCoeff : Fin 4 → Fin 26 → ℤ := ![
  ![1, 1, 1, -1, 1, -1, 1, -1, 1, 1, 1, 1, 1, 1, 1, 1, -1, 1, 1, -1, 1, -1, 1, 1, 1, 1],
  ![1, 1, -1, 1, 1, 1, -1, 1, 1, -1, 1, 1, 1, 1, -1, 1, 1, -1, 1, 1, 1, 1, -1, 1, 1, 1],
  ![1, -1, 1, -1, -1, 1, 1, 1, -1, 1, 1, 1, -1, -1, 1, -1, 1, 1, 1, -1, -1, 1, 1, -1, 1, 1],
  ![-1, 1, 1, 1, 1, -1, -1, 1, -1, 1, 1, 1, 1, -1, -1, 1, -1, 1, -1, 1, 1, 1, 1, 1, -1, 1]]

-- The extra entries record the two-dimensional zero-weight block, which is not monomial.
private def weylMatrix (i : Fin 4) : Matrix (Fin 26) (Fin 26) ℤ :=
  Matrix.of fun a b ↦ (if a = weylTarget i b then weylCoeff i b else 0) +
    if i = 2 ∧ a = 13 ∧ b = 13 then 1 else
      if i = 3 ∧ a = 13 ∧ b = 12 then -1 else 0

private def positiveMatrix (i : Fin 4) : Matrix (Fin 26) (Fin 26) ℤ :=
  Matrix.of fun a b ↦ (if a = b then 1 else 0) +
    (if a = raisingTarget i b then raisingCoeff i b else 0) +
    (if a = raisingDividedSquareTarget i b then raisingDividedSquareCoeff i b else 0)

private def negativeMatrix (i : Fin 4) : Matrix (Fin 26) (Fin 26) ℤ :=
  Matrix.of fun a b ↦ (if a = b then 1 else 0) -
    (if a = loweringTarget i b then loweringCoeff i b else 0) +
    (if a = loweringDividedSquareTarget i b then loweringDividedSquareCoeff i b else 0)

/-! ### Row-by-row certificates

The integral certificates are checked one row at a time. Multiplying a row vector by any of
these sparse matrices reads at most three of its coordinates, so the kernel never evaluates a
twenty-six-term matrix-product sum; zero coefficients are tested first, so that the kernel
skips the coordinates they would multiply. -/

private theorem vecMul_positiveMatrix (v : Fin 26 → ℤ) (i : Fin 4) :
    v ᵥ* positiveMatrix i = fun b ↦ v b +
      (if raisingCoeff i b = 0 then 0 else v (raisingTarget i b) * raisingCoeff i b) +
      (if raisingDividedSquareCoeff i b = 0 then 0 else
        v (raisingDividedSquareTarget i b) * raisingDividedSquareCoeff i b) := by
  ext b
  simp only [Matrix.vecMul, dotProduct, positiveMatrix, Matrix.of_apply, mul_add, mul_ite,
    mul_one, mul_zero, Finset.sum_add_distrib, Fintype.sum_ite_eq']
  split_ifs <;> simp [*]

private theorem vecMul_negativeMatrix (v : Fin 26 → ℤ) (i : Fin 4) :
    v ᵥ* negativeMatrix i = fun b ↦ v b -
      (if loweringCoeff i b = 0 then 0 else v (loweringTarget i b) * loweringCoeff i b) +
      (if loweringDividedSquareCoeff i b = 0 then 0 else
        v (loweringDividedSquareTarget i b) * loweringDividedSquareCoeff i b) := by
  ext b
  simp only [Matrix.vecMul, dotProduct, negativeMatrix, Matrix.of_apply, mul_add, mul_sub,
    mul_ite, mul_one, mul_zero, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Fintype.sum_ite_eq']
  split_ifs <;> simp [*]

private theorem vecMul_map_weylMatrix {A : Type*} [CommRing A] (v : Fin 26 → A) (i : Fin 4) :
    v ᵥ* (weylMatrix i).map (Int.cast : ℤ → A) = fun b ↦ v (weylTarget i b) * weylCoeff i b +
      if i = 2 ∧ b = 13 then v 13 else if i = 3 ∧ b = 12 then -v 13 else 0 := by
  ext b
  simp only [Matrix.vecMul, dotProduct, weylMatrix, Matrix.map_apply, Matrix.of_apply,
    Int.cast_add, Int.cast_ite, Int.cast_zero, Int.cast_one, Int.cast_neg, mul_add, mul_ite,
    mul_one, mul_zero, mul_neg, Finset.sum_add_distrib, Fintype.sum_ite_eq']
  congr 1
  rw [Finset.sum_eq_single 13 (fun a _ ha ↦ by simp [ha]) (by simp)]
  simp

private theorem vecMul_weylMatrix (v : Fin 26 → ℤ) (i : Fin 4) :
    v ᵥ* weylMatrix i = fun b ↦ v (weylTarget i b) * weylCoeff i b +
      if i = 2 ∧ b = 13 then v 13 else if i = 3 ∧ b = 12 then -v 13 else 0 := by
  have h : (weylMatrix i).map (Int.cast : ℤ → ℤ) = weylMatrix i :=
    Matrix.ext fun _ _ ↦ Int.cast_id
  simpa only [h, Int.cast_id] using vecMul_map_weylMatrix v i

private theorem vecMul_list_prod_weylMatrix (l : List (Fin 4)) (v : Fin 26 → ℤ) :
    v ᵥ* (l.map weylMatrix).prod = l.foldl (fun w i ↦ w ᵥ* weylMatrix i) v := by
  induction l generalizing v with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, ← Matrix.vecMul_vecMul, ih, List.foldl_cons]

private theorem weylMatrix_certificate : ∀ i : Fin 4,
    positiveMatrix i * negativeMatrix i * positiveMatrix i = weylMatrix i := by
  intro i
  refine Matrix.ext_row fun a ↦ ?_
  rw [← Matrix.single_one_vecMul, ← Matrix.single_one_vecMul, ← Matrix.vecMul_vecMul,
    ← Matrix.vecMul_vecMul]
  simp only [vecMul_positiveMatrix, vecMul_negativeMatrix, vecMul_weylMatrix]
  revert a
  fin_cases i <;> decide +kernel

private theorem braid_certificate_of_lt : ∀ i j : Fin 4, i < j →
    ((CoxeterSystem.braidWord CoxeterMatrix.F₄ i j).map weylMatrix).prod =
      ((CoxeterSystem.braidWord CoxeterMatrix.F₄ j i).map weylMatrix).prod := by
  intro i j hij
  refine Matrix.ext_row fun a ↦ ?_
  rw [← Matrix.single_one_vecMul, ← Matrix.single_one_vecMul, vecMul_list_prod_weylMatrix,
    vecMul_list_prod_weylMatrix]
  simp only [vecMul_weylMatrix]
  revert hij a
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem braid_certificate : ∀ i j : Fin 4,
    ((CoxeterSystem.braidWord CoxeterMatrix.F₄ i j).map weylMatrix).prod =
      ((CoxeterSystem.braidWord CoxeterMatrix.F₄ j i).map weylMatrix).prod := by
  intro i j
  rcases lt_trichotomy i j with h | rfl | h
  · exact braid_certificate_of_lt i j h
  · rfl
  · exact (braid_certificate_of_lt j i h).symm

private theorem coe_simpleWeylPoint_int (i : Fin 4) :
    ((simpleWeylPoint i ℤ : Matrix.GeneralLinearGroup (Fin 26) ℤ) :
      Matrix (Fin 26) (Fin 26) ℤ) = weylMatrix i := by
  have hp : ((rootSubgroupPoints (.inl i) ℤ (Multiplicative.ofAdd 1) :
      Matrix.GeneralLinearGroup (Fin 26) ℤ) : Matrix (Fin 26) (Fin 26) ℤ) =
        positiveMatrix i := by
    rw [coe_rootSubgroupPoints_inl]
    ext a b
    simp [positiveMatrix, Matrix.one_apply]
  have hn : ((rootSubgroupPoints (.inr i) ℤ (Multiplicative.ofAdd (-1)) :
      Matrix.GeneralLinearGroup (Fin 26) ℤ) : Matrix (Fin 26) (Fin 26) ℤ) =
        negativeMatrix i := by
    rw [coe_rootSubgroupPoints_inr]
    ext a b
    simp [negativeMatrix, Matrix.one_apply, sub_eq_add_neg]
  simpa only [simpleWeylPoint_def, Subgroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul,
    hp, hn] using weylMatrix_certificate i

private theorem coe_simpleWeylPoint_eq_map_weylMatrix (i : Fin 4) (A : Type*) [CommRing A] :
    ((simpleWeylPoint i A : Matrix.GeneralLinearGroup (Fin 26) A) :
      Matrix (Fin 26) (Fin 26) A) = (weylMatrix i).map (Int.cast : ℤ → A) := by
  ext a b
  rw [← map_simpleWeylPoint (Int.castRingHom A) i,
    GeneralLinear.IntegralPointsPresentation.coe_map_apply, coe_simpleWeylPoint_int,
    Matrix.map_apply, eq_intCast]

/-- The entries of the simple Weyl representative `nᵢ` over every commutative ring. Its column
`b` has the entry `weylCoeff i b` in row `weylTarget i b`. The only further entries lie in the
two-dimensional zero-weight block, for the two short nodes: `n₂` has the entry `1` at `(13, 13)`
and `n₃` has the entry `-1` at `(13, 12)`. -/
theorem coe_simpleWeylPoint_apply (i : Fin 4) (A : Type*) [CommRing A] (a b : Fin 26) :
    ((simpleWeylPoint i A : Matrix.GeneralLinearGroup (Fin 26) A) :
        Matrix (Fin 26) (Fin 26) A) a b =
      (if a = weylTarget i b then (weylCoeff i b : A) else 0) +
        if i = 2 ∧ a = 13 ∧ b = 13 then 1 else if i = 3 ∧ a = 13 ∧ b = 12 then -1 else 0 := by
  simp only [coe_simpleWeylPoint_eq_map_weylMatrix, weylMatrix, Matrix.map_apply, Matrix.of_apply,
    Int.cast_add, Int.cast_ite, Int.cast_zero, Int.cast_one, Int.cast_neg]

/-- Multiplying a row vector by the simple Weyl representative `nᵢ`, over every commutative
ring: the coordinate `b` of the product reads the coordinate `weylTarget i b` with the sign
`weylCoeff i b`, and the coordinate `13` for the two columns of the zero-weight block in which
the representatives of the short nodes are not monomial. Row-by-row evaluations of words in the
Weyl representatives rewrite with this rule. -/
theorem vecMul_coe_simpleWeylPoint (i : Fin 4) (A : Type*) [CommRing A] (v : Fin 26 → A) :
    v ᵥ* ((simpleWeylPoint i A : Matrix.GeneralLinearGroup (Fin 26) A) :
        Matrix (Fin 26) (Fin 26) A) =
      fun b ↦ v (weylTarget i b) * weylCoeff i b +
        if i = 2 ∧ b = 13 then v 13 else if i = 3 ∧ b = 12 then -v 13 else 0 := by
  rw [coe_simpleWeylPoint_eq_map_weylMatrix, vecMul_map_weylMatrix]

private theorem coe_weylWordPoint_int (l : List (Fin 4)) :
    ((weylWordPoint l ℤ : Matrix.GeneralLinearGroup (Fin 26) ℤ) :
      Matrix (Fin 26) (Fin 26) ℤ) = (l.map weylMatrix).prod := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [weylWordPoint_cons, Subgroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul,
      coe_simpleWeylPoint_int, ih, List.map_cons, List.prod_cons]

/-- The pinned Weyl representatives satisfy every F₄ braid relation, including the
four-letter relation across the double bond. This holds over arbitrary commutative rings. -/
theorem weylWordPoint_braid (i j : Fin 4) (A : Type*) [CommRing A] :
    weylWordPoint (CoxeterSystem.braidWord CoxeterMatrix.F₄ i j) A =
      weylWordPoint (CoxeterSystem.braidWord CoxeterMatrix.F₄ j i) A := by
  have h : weylWordPoint (CoxeterSystem.braidWord CoxeterMatrix.F₄ i j) ℤ =
      weylWordPoint (CoxeterSystem.braidWord CoxeterMatrix.F₄ j i) ℤ := by
    apply Subtype.ext
    apply Units.ext
    rw [coe_weylWordPoint_int, coe_weylWordPoint_int]
    exact braid_certificate i j
  have hmap := congrArg ((pointsPresentation ℤ).map (pointsPresentation A) (Int.castRingHom A)) h
  rw [map_weylWordPoint, map_weylWordPoint] at hmap
  exact hmap

end TauCeti.F4ShortRoot
