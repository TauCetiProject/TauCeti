/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.LinearAlgebra.Matrix.Determinant.RankOne
import TauCeti.LinearAlgebra.Matrix.MvPolynomial.Basic

/-!
# Determinants of multivariate rank-one matrix pencils

For a base matrix `D : Matrix n n R` and families of column and row vectors `u v : ι → n → R` over
a commutative ring `R`, the multivariate rank-one pencil
`Matrix.rankOnePencil D u v` is
`X none • 1 + D.map C + ∑ t, X (some t) • (vecMulVec (u t) (v t)).map C`,
with entries in `MvPolynomial (Option ι) R`.

Viewed as a univariate polynomial in `X none` via `MvPolynomial.optionEquivLeft`, its determinant
is the characteristic polynomial of `-(D.map C + ∑ t, X t • (vecMulVec (u t) (v t)).map C)`; in
particular it is monic in `X none`, and specializing the remaining variables to `z : ι → R` yields
the characteristic polynomial of `-(D + ∑ t, z t • vecMulVec (u t) (v t))`. Because each variable
`X (some t)` multiplies a rank-one matrix, the adjugate matrix determinant lemma shows that the
determinant is multiaffine: it has partial degree at most `1` in every `X (some t)`.

## Main definitions

* `Matrix.rankOnePencil`: the multivariate matrix pencil
  `X none • 1 + D.map C + ∑ t, X (some t) • (vecMulVec (u t) (v t)).map C`.

## Main results

* `Matrix.rankOnePencil_eq`, `Matrix.rankOnePencil_apply`: definitional and entrywise formulas for
  `Matrix.rankOnePencil`.
* `Matrix.optionEquivLeft_det_rankOnePencil`: under `MvPolynomial.optionEquivLeft`, the determinant
  of `rankOnePencil D u v` is the characteristic polynomial of
  `-(D.map C + ∑ t, X t • (vecMulVec (u t) (v t)).map C)`.
* `Matrix.monic_optionEquivLeft_det_rankOnePencil`: the determinant of `rankOnePencil D u v` is
  monic in `X none`.
* `Matrix.map_eval_optionEquivLeft_det_rankOnePencil`: specializing the `some` variables of
  `optionEquivLeft R ι (rankOnePencil D u v).det` at `z : ι → R` yields
  `(-(D + ∑ t, z t • vecMulVec (u t) (v t))).charpoly`.
* `Matrix.degreeOf_det_rankOnePencil_le_one`: the determinant of `rankOnePencil D u v` has partial
  degree at most `1` in each `X (some t₀)`.
-/

public section

namespace Matrix

open MvPolynomial

section CommSemiring

variable {R n ι : Type*} [CommSemiring R] [DecidableEq n] [Fintype ι]

/-- The multivariate rank-one matrix pencil
`X none • 1 + D.map C + ∑ t, X (some t) • (vecMulVec (u t) (v t)).map C`. -/
noncomputable def rankOnePencil (D : Matrix n n R) (u v : ι → n → R) :
    Matrix n n (MvPolynomial (Option ι) R) :=
  (X none : MvPolynomial (Option ι) R) • 1 + D.map C +
    ∑ t, (X (some t) : MvPolynomial (Option ι) R) • (vecMulVec (u t) (v t)).map C

/-- Definitional expansion of `Matrix.rankOnePencil`. -/
theorem rankOnePencil_eq (D : Matrix n n R) (u v : ι → n → R) :
    rankOnePencil D u v =
      (X none : MvPolynomial (Option ι) R) • 1 + D.map C +
        ∑ t, (X (some t) : MvPolynomial (Option ι) R) • (vecMulVec (u t) (v t)).map C := by
  rfl

@[simp]
theorem rankOnePencil_apply (D : Matrix n n R) (u v : ι → n → R) (i j : n) :
    rankOnePencil D u v i j =
      ((X none : MvPolynomial (Option ι) R) • (1 : Matrix n n (MvPolynomial (Option ι) R))) i j +
      C (D i j) +
      ∑ t, (X (some t) : MvPolynomial (Option ι) R) * C (vecMulVec (u t) (v t) i j) := by
  simp [rankOnePencil, Matrix.sum_apply]

end CommSemiring

section CommRing

variable {R n ι : Type*} [CommRing R] [Fintype n] [DecidableEq n] [Fintype ι]

/-- Viewed as a univariate polynomial in `X none` via `MvPolynomial.optionEquivLeft`, the
determinant of `rankOnePencil D u v` is the characteristic polynomial of
`-(D.map C + ∑ t, X t • (vecMulVec (u t) (v t)).map C)`. -/
theorem optionEquivLeft_det_rankOnePencil (D : Matrix n n R) (u v : ι → n → R) :
    optionEquivLeft R ι (rankOnePencil D u v).det =
      (-(D.map C + ∑ t, (X t : MvPolynomial ι R) • (vecMulVec (u t) (v t)).map C)).charpoly := by
  rw [Matrix.charpoly, Matrix.charmatrix, ← AlgEquiv.coe_toAlgHom, AlgHom.map_det]
  congr 1
  ext i j
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, rankOnePencil_apply,
    Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.sub_apply,
    Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply, Matrix.neg_apply,
    map_add, map_sum, map_mul, map_neg, smul_eq_mul, AlgEquiv.coe_toAlgHom,
    optionEquivLeft_X_none, optionEquivLeft_X_some, optionEquivLeft_C]
  split_ifs <;> simp [sub_eq_add_neg, add_assoc]

/-- The determinant of `rankOnePencil D u v` is monic in `X none` under
`MvPolynomial.optionEquivLeft`. -/
theorem monic_optionEquivLeft_det_rankOnePencil (D : Matrix n n R) (u v : ι → n → R) :
    (optionEquivLeft R ι (rankOnePencil D u v).det).Monic := by
  rw [optionEquivLeft_det_rankOnePencil]
  exact Matrix.charpoly_monic _

/-- Specializing the coefficients of `optionEquivLeft R ι (rankOnePencil D u v).det` at `z : ι → R`
yields the characteristic polynomial of `-(D + ∑ t, z t • vecMulVec (u t) (v t))`. -/
theorem map_eval_optionEquivLeft_det_rankOnePencil (D : Matrix n n R) (u v : ι → n → R)
    (z : ι → R) :
    (optionEquivLeft R ι (rankOnePencil D u v).det).map (eval z) =
      (-(D + ∑ t, z t • vecMulVec (u t) (v t))).charpoly := by
  rw [optionEquivLeft_det_rankOnePencil, ← Matrix.charpoly_map]
  congr 1
  ext i j
  simp [Matrix.sum_apply, vecMulVec_apply]

/-- The determinant of `rankOnePencil D u v` is multiaffine: its partial degree in each variable
`X (some t₀)` is at most `1`. -/
theorem degreeOf_det_rankOnePencil_le_one (D : Matrix n n R) (u v : ι → n → R) (t₀ : ι) :
    (rankOnePencil D u v).det.degreeOf (some t₀) ≤ 1 := by
  classical
  rcases subsingleton_or_nontrivial R with _ | _
  · simp [Subsingleton.elim (rankOnePencil D u v).det 0]
  let A : Matrix n n (MvPolynomial (Option ι) R) :=
    (X none : MvPolynomial (Option ι) R) • 1 + D.map C +
      ∑ t ∈ Finset.univ.erase t₀, (X (some t) : MvPolynomial (Option ι) R) •
        (vecMulVec (u t) (v t)).map C
  let u₀ : n → MvPolynomial (Option ι) R := fun i ↦ C (u t₀ i)
  let v₀ : n → MvPolynomial (Option ι) R := fun i ↦ C (v t₀ i)
  have hsplit : rankOnePencil D u v =
      A + (X (some t₀) : MvPolynomial (Option ι) R) • vecMulVec u₀ v₀ := by
    rw [rankOnePencil, ← Finset.add_sum_erase _ _ (Finset.mem_univ t₀)]
    have hvu : (vecMulVec (u t₀) (v t₀)).map (C : R → MvPolynomial (Option ι) R) =
        vecMulVec u₀ v₀ := by ext i j; simp [vecMulVec_apply, u₀, v₀]
    rw [hvu]; simp only [A]; abel
  have hA : ∀ i j, (A i j).degreeOf (some t₀) = 0 := fun i j ↦ by
    have hsum : (∑ t ∈ Finset.univ.erase t₀,
        ((X (some t) : MvPolynomial (Option ι) R) • (vecMulVec (u t) (v t)).map C) i j).degreeOf
        (some t₀) = 0 := by
      refine Nat.eq_zero_of_le_zero ((degreeOf_sum_le _ _ _).trans (Finset.sup_le fun t ht ↦ ?_))
      have hne : t₀ ≠ t := (Finset.mem_erase.1 ht).1.symm
      rw [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
      exact (degreeOf_mul_le _ _ _).trans (by simp [degreeOf_X, hne, degreeOf_C])
    have h1 : (((X none : MvPolynomial (Option ι) R) •
        (1 : Matrix n n (MvPolynomial (Option ι) R))) i j).degreeOf (some t₀) = 0 := by
      by_cases hij : i = j <;> simp [hij, degreeOf_X]
    simp only [A, Matrix.add_apply, Matrix.map_apply, Matrix.sum_apply]
    exact Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans
      (max_le ((degreeOf_add_le _ _ _).trans (max_le h1.le (by simp [degreeOf_C]))) hsum.le))
  have hAu : ∀ i j, ((A + vecMulVec u₀ v₀) i j).degreeOf (some t₀) = 0 := fun i j ↦ by
    rw [Matrix.add_apply, Matrix.vecMulVec_apply]
    exact Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans
      (max_le (hA i j).le (by simp only [u₀, v₀, ← map_mul, degreeOf_C, le_rfl])))
  rw [hsplit, det_add_smul_vecMulVec]
  have h0A : A.det.degreeOf (some t₀) = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_det_le_sum A (some t₀) 0 fun k l ↦ (hA k l).le).trans
      (by simp))
  have h0Au : (A + vecMulVec u₀ v₀).det.degreeOf (some t₀) = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_det_le_sum _ (some t₀) 0 fun k l ↦ (hAu k l).le).trans
      (by simp))
  have hdiff : ((A + vecMulVec u₀ v₀).det - A.det).degreeOf (some t₀) = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_sub_le _ _ _).trans (max_le h0Au.le h0A.le))
  exact (degreeOf_add_le _ _ _).trans (max_le (by omega) ((degreeOf_mul_le _ _ _).trans
    (by simp [hdiff])))

end CommRing

end Matrix
