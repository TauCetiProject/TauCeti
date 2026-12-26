/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.Algebra.Polynomial.Div
import TauCeti.Algebra.Polynomial.AlgebraMap

/-!
# Right evaluation and division of matrix polynomials

For a square matrix polynomial `A : Matrix n n R[X]` over a commutative ring `R`, identifying
`Matrix n n R[X]` with `(Matrix n n R)[X]` via `matPolyEquiv` defines right evaluation at a matrix
`B : Matrix n n R` (`Matrix.evalRight`) and right Euclidean division by `charmatrix B = z I - B`
(`Matrix.divByCharmatrixRight`) in terms of polynomial evaluation and `Polynomial.divByMonicRight`.

Right evaluation `Matrix.evalRight` works over any commutative semiring `R`. When
`B = V * diagonal a * V⁻¹` for an invertible matrix `V` and `a : n → R`, right evaluation of `A` at
`B` vanishes if and only if each column `j` of `V` lies in the kernel of `A(a j)`
(`Matrix.evalRight_conj_diagonal_eq_zero_iff`). Over a commutative ring `R`, right Euclidean
division gives `A.divByCharmatrixRight B * charmatrix B + (A.evalRight B).map C = A`, so `A` has
`charmatrix B` as a right divisor if and only if `A.evalRight B = 0`.

## Main definitions

* `Matrix.evalRight`: right evaluation of a matrix polynomial `A` at a matrix `B`.
* `Matrix.divByCharmatrixRight`: right quotient of `A` by `charmatrix B`.

## Main results

* `Matrix.evalRight_conj_diagonal_eq_zero_iff`: `A.evalRight (V * diagonal a * V⁻¹) = 0` if and
  only if column `j` of `V` lies in `ker A(a j)` for every `j`.
* `Matrix.divByCharmatrixRight_mul_add_evalRight`, `Matrix.mul_charmatrix_add_map_C_eq_iff`:
  existence and uniqueness of right Euclidean division by `charmatrix B`.
* `Matrix.exists_mul_charmatrix_iff_evalRight_eq_zero`: `A` has `charmatrix B` as a right divisor
  if and only if `A.evalRight B = 0`.
* `Matrix.leadingCoeff_matPolyEquiv_divByCharmatrixRight`,
  `Matrix.monic_matPolyEquiv_divByCharmatrixRight`,
  `Matrix.natDegree_matPolyEquiv_divByCharmatrixRight`: leading-coefficient, monicity, and
  degree formulas for `A.divByCharmatrixRight B`.

## References

* I. Gohberg, P. Lancaster, and L. Rodman, *Matrix Polynomials*, Academic Press (1982),
  for right division and the right-divisor criterion for matrix polynomials (cited in
  Borodin, *Ann. of Math.* **160** (2004), Lemma 3.2).
-/

public section

open Polynomial

namespace Matrix

section CommSemiring

variable {R n : Type*} [CommSemiring R] [Fintype n] [DecidableEq n]

/-- Right evaluation of a matrix polynomial `A = ∑ k, A_k z^k` at a matrix `B`, defined as
`∑ k, A_k * B^k` via `matPolyEquiv`. -/
noncomputable def evalRight (A : Matrix n n R[X]) (B : Matrix n n R) : Matrix n n R :=
  (matPolyEquiv A).eval B

/-- Unfolding lemma for `Matrix.evalRight`. -/
theorem evalRight_def (A : Matrix n n R[X]) (B : Matrix n n R) :
    A.evalRight B = (matPolyEquiv A).eval B := (rfl)

/-- Right evaluation of the zero matrix polynomial is zero. -/
@[simp]
theorem evalRight_zero (B : Matrix n n R) : (0 : Matrix n n R[X]).evalRight B = 0 := by
  simp [evalRight]

/-- Right evaluation of the identity matrix polynomial is `1`. -/
@[simp]
theorem evalRight_one (B : Matrix n n R) : (1 : Matrix n n R[X]).evalRight B = 1 := by
  simp [evalRight]

/-- Right evaluation of the variable matrix polynomial `diagonal (fun _ => X)` at `B` is `B`. -/
@[simp]
theorem evalRight_diagonal_X (B : Matrix n n R) :
    (diagonal fun _ : n => (X : R[X])).evalRight B = B := by
  rw [evalRight, matPolyEquiv_diagonal_X, eval_X]

/-- Right evaluation is additive. -/
@[simp]
theorem evalRight_add (A₁ A₂ : Matrix n n R[X]) (B : Matrix n n R) :
    (A₁ + A₂).evalRight B = A₁.evalRight B + A₂.evalRight B := by
  simp [evalRight]

/-- Right evaluation of a constant matrix polynomial is the matrix itself. -/
@[simp↓]
theorem evalRight_map_C (M B : Matrix n n R) : (M.map C).evalRight B = M := by
  simp [evalRight]

/-- Left multiplication by a constant matrix commutes with right evaluation. -/
@[simp↓]
theorem evalRight_map_C_mul (L : Matrix n n R) (A : Matrix n n R[X]) (B : Matrix n n R) :
    (L.map C * A).evalRight B = L * A.evalRight B := by
  simp [evalRight, eval_C_mul]

/-- Scalar multiplication by a polynomial `p : R[X]` multiplies right evaluation at `B` on the
right by `aeval B p`. -/
@[simp]
theorem evalRight_smul (p : R[X]) (A : Matrix n n R[X]) (B : Matrix n n R) :
    (p • A).evalRight B = A.evalRight B * aeval B p := by
  have h : p • A = A * (p • 1) := by rw [Matrix.mul_smul, Matrix.mul_one]
  rw [h, evalRight, map_mul, matPolyEquiv_smul_one, evalRight, ← eval_map_algebraMap,
    ← Polynomial.eval₂_id]
  apply Polynomial.eval₂_mul_noncomm (RingHom.id _) B
  intro k
  rw [RingHom.id_apply, coeff_map]
  exact Algebra.commute_algebraMap_left _ _

/-- Right evaluation at a scalar matrix `r • 1` is entrywise polynomial evaluation at `r`. -/
theorem evalRight_scalar (A : Matrix n n R[X]) (r : R) :
    A.evalRight (scalar n r) = A.map (eval r) := by
  rw [evalRight, matPolyEquiv_eval_eq_map]

/-- Right evaluation at a constant diagonal matrix is entrywise polynomial evaluation. -/
@[simp]
theorem evalRight_diagonal_const (A : Matrix n n R[X]) (r : R) :
    A.evalRight (diagonal fun _ => r) = A.map (eval r) := by
  rw [← scalar_apply, evalRight_scalar]

/-- Right evaluation at `0` is entrywise polynomial evaluation at `0`. -/
@[simp]
theorem evalRight_at_zero (A : Matrix n n R[X]) : A.evalRight 0 = A.map (eval 0) := by
  simpa using evalRight_scalar A 0

/-- Right evaluation at `1` is entrywise polynomial evaluation at `1`. -/
@[simp]
theorem evalRight_at_one (A : Matrix n n R[X]) : A.evalRight 1 = A.map (eval 1) := by
  simpa using evalRight_scalar A 1

/-- Right evaluation at `V * diagonal a * V⁻¹` multiplied on the right by `V` evaluates `A` at
`a j` on column `j` of `V`. -/
theorem evalRight_conj_diagonal_mul_apply (A : Matrix n n R[X]) (V : GL n R) (a : n → R)
    (i j : n) :
    (A.evalRight (V.val * diagonal a * V⁻¹.val) * V.val) i j =
      (A.map (eval (a j)) *ᵥ (fun r => V.val r j)) i := by
  have hsum : A.evalRight (V.val * diagonal a * V⁻¹.val) * V.val =
      ∑ k ∈ (matPolyEquiv A).support,
        ((matPolyEquiv A).coeff k * V.val) * diagonal (a ^ k) := by
    rw [evalRight, eval_eq_sum, Polynomial.sum_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_assoc ((matPolyEquiv A).coeff k), Units.conj_pow, Units.inv_mul_cancel_right,
      diagonal_pow, mul_assoc]
  rw [hsum, Matrix.sum_apply]
  simp_rw [Matrix.mul_diagonal, Pi.pow_apply, Matrix.mul_apply, mulVec, dotProduct, map_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [eval_eq_sum, Polynomial.sum_def, Finset.sum_mul]
  refine (Finset.sum_subset (support_subset_support_matPolyEquiv A i r) ?_).symm.trans ?_
  · intro k _ hk
    simp [notMem_support_iff.mp hk]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [matPolyEquiv_coeff_apply]
    ring

/-- Right evaluation at `V * diagonal a * V⁻¹` vanishes if and only if each column `j` of `V`
lies in `ker A(a j)`. -/
theorem evalRight_conj_diagonal_eq_zero_iff (A : Matrix n n R[X]) (V : GL n R) (a : n → R) :
    A.evalRight (V.val * diagonal a * V⁻¹.val) = 0 ↔
      ∀ j, A.map (eval (a j)) *ᵥ (fun r => V.val r j) = 0 := by
  refine ⟨fun h j => funext fun i => ?_, fun h => ?_⟩
  · have h0 := evalRight_conj_diagonal_mul_apply A V a i j
    rw [h, Matrix.zero_mul, Matrix.zero_apply] at h0
    exact h0.symm
  · have hmul : A.evalRight (V.val * diagonal a * V⁻¹.val) * V.val = 0 := by
      ext i j
      rw [evalRight_conj_diagonal_mul_apply A V a i j, h j]
      simp
    calc
      A.evalRight (V.val * diagonal a * V⁻¹.val)
          = (A.evalRight (V.val * diagonal a * V⁻¹.val) * V.val) * V⁻¹.val := by
            simp [mul_assoc]
      _ = 0 := by rw [hmul, zero_mul]

end CommSemiring

section CommRing

variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- Right evaluation commutes with negation. -/
@[simp]
theorem evalRight_neg (A : Matrix n n R[X]) (B : Matrix n n R) :
    (-A).evalRight B = -(A.evalRight B) := by
  simp [evalRight]

/-- Right evaluation respects subtraction. -/
@[simp]
theorem evalRight_sub (A₁ A₂ : Matrix n n R[X]) (B : Matrix n n R) :
    (A₁ - A₂).evalRight B = A₁.evalRight B - A₂.evalRight B := by
  simp [evalRight]

/-- Right evaluation of `charmatrix M` at `B` equals `B - M`. -/
@[simp↓]
theorem evalRight_charmatrix (M B : Matrix n n R) :
    (charmatrix M).evalRight B = B - M := by
  rw [evalRight, matPolyEquiv_charmatrix, eval_sub, eval_X, eval_C]

/-- Right evaluation of `D * charmatrix B` at `B` vanishes. -/
@[simp↓]
theorem evalRight_mul_charmatrix_self (D : Matrix n n R[X]) (B : Matrix n n R) :
    (D * charmatrix B).evalRight B = 0 := by
  rw [evalRight, map_mul, matPolyEquiv_charmatrix, eval_mul_X_sub_C]

/-- Right quotient of a matrix polynomial `A` by `charmatrix B = z I - B`. -/
noncomputable def divByCharmatrixRight (A : Matrix n n R[X]) (B : Matrix n n R) :
    Matrix n n R[X] :=
  matPolyEquiv.symm ((matPolyEquiv A).divByMonicRight (X - C B))

/-- Unfolding lemma for `Matrix.divByCharmatrixRight`. -/
theorem divByCharmatrixRight_def (A : Matrix n n R[X]) (B : Matrix n n R) :
    A.divByCharmatrixRight B = matPolyEquiv.symm ((matPolyEquiv A).divByMonicRight (X - C B)) :=
  (rfl)

/-- Right division of `0` by `charmatrix B` yields `0`. -/
@[simp]
theorem divByCharmatrixRight_zero (B : Matrix n n R) :
    (0 : Matrix n n R[X]).divByCharmatrixRight B = 0 := by
  simp [divByCharmatrixRight]

/-- Right division by `charmatrix B` is additive. -/
theorem divByCharmatrixRight_add (A₁ A₂ : Matrix n n R[X]) (B : Matrix n n R) :
    (A₁ + A₂).divByCharmatrixRight B =
      A₁.divByCharmatrixRight B + A₂.divByCharmatrixRight B := by
  simp [divByCharmatrixRight, add_divByMonicRight]

/-- Right division by `charmatrix B` commutes with negation. -/
theorem divByCharmatrixRight_neg (A : Matrix n n R[X]) (B : Matrix n n R) :
    (-A).divByCharmatrixRight B = -(A.divByCharmatrixRight B) := by
  simp [divByCharmatrixRight, neg_divByMonicRight]

/-- Right division by `charmatrix B` respects subtraction. -/
theorem divByCharmatrixRight_sub (A₁ A₂ : Matrix n n R[X]) (B : Matrix n n R) :
    (A₁ - A₂).divByCharmatrixRight B =
      A₁.divByCharmatrixRight B - A₂.divByCharmatrixRight B := by
  simp [divByCharmatrixRight, sub_divByMonicRight]

/-- Right division of a constant matrix polynomial by `charmatrix B` is `0`. -/
@[simp↓]
theorem divByCharmatrixRight_map_C (M B : Matrix n n R) :
    (M.map C).divByCharmatrixRight B = 0 := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  rcases isEmpty_or_nonempty n with _ | _
  · exact Subsingleton.elim _ _
  apply matPolyEquiv.injective
  have hlt : (C M).degree < (X - C B).degree := by
    rw [degree_X_sub_C]
    exact lt_of_le_of_lt degree_C_le (WithBot.coe_lt_coe.mpr Nat.zero_lt_one)
  simpa [divByCharmatrixRight] using (divByMonicRight_eq_zero_iff (monic_X_sub_C B)).mpr hlt

/-- Right division of `1` by `charmatrix B` yields `0`. -/
@[simp]
theorem divByCharmatrixRight_one (B : Matrix n n R) :
    (1 : Matrix n n R[X]).divByCharmatrixRight B = 0 := by
  rw [← Matrix.map_one C (map_zero C) (map_one C), divByCharmatrixRight_map_C]

/-- Left multiplication by a constant matrix commutes with right division by `charmatrix B`. -/
@[simp↓]
theorem divByCharmatrixRight_map_C_mul (L : Matrix n n R) (A : Matrix n n R[X])
    (B : Matrix n n R) :
    (L.map C * A).divByCharmatrixRight B = L.map C * A.divByCharmatrixRight B := by
  apply matPolyEquiv.injective
  simp [divByCharmatrixRight, matPolyEquiv_map_C, C_mul_divByMonicRight]

/-- Right Euclidean division by `charmatrix B`:
`A.divByCharmatrixRight B * charmatrix B + (A.evalRight B).map C = A`. -/
theorem divByCharmatrixRight_mul_add_evalRight (A : Matrix n n R[X]) (B : Matrix n n R) :
    A.divByCharmatrixRight B * charmatrix B + (A.evalRight B).map C = A := by
  apply matPolyEquiv.injective
  have h := modByMonicRight_add_div (matPolyEquiv A) (X - C B)
  rw [modByMonicRight_X_sub_C_eq_C_eval] at h
  simpa [divByCharmatrixRight, evalRight, matPolyEquiv_charmatrix, matPolyEquiv_map_C,
    add_comm] using h

/-- If `A.evalRight B = 0`, then `A.divByCharmatrixRight B * charmatrix B = A`. -/
theorem divByCharmatrixRight_mul_charmatrix_eq {A : Matrix n n R[X]} {B : Matrix n n R}
    (h : A.evalRight B = 0) : A.divByCharmatrixRight B * charmatrix B = A := by
  have hdiv := divByCharmatrixRight_mul_add_evalRight A B
  rwa [h, Matrix.map_zero _ C_0, add_zero] at hdiv

/-- Right division by `charmatrix B` cancels right multiplication by `charmatrix B`. -/
@[simp↓]
theorem mul_divByCharmatrixRight_cancel (D : Matrix n n R[X]) (B : Matrix n n R) :
    (D * charmatrix B).divByCharmatrixRight B = D := by
  apply matPolyEquiv.injective
  simp only [divByCharmatrixRight, AlgEquiv.apply_symm_apply, map_mul, matPolyEquiv_charmatrix]
  exact mul_divByMonicRight_cancel_right (matPolyEquiv D) (monic_X_sub_C B)

/-- Uniqueness of right Euclidean division by `charmatrix B`:
`D * charmatrix B + M.map C = A` if and only if `D = A.divByCharmatrixRight B` and
`M = A.evalRight B`. -/
theorem mul_charmatrix_add_map_C_eq_iff {A D : Matrix n n R[X]} {B M : Matrix n n R} :
    D * charmatrix B + M.map C = A ↔ D = A.divByCharmatrixRight B ∧ M = A.evalRight B := by
  refine ⟨?_, ?_⟩
  · rintro rfl
    refine ⟨?_, ?_⟩
    · rw [divByCharmatrixRight_add, mul_divByCharmatrixRight_cancel,
        divByCharmatrixRight_map_C, add_zero]
    · rw [evalRight_add, evalRight_mul_charmatrix_self, evalRight_map_C, zero_add]
  · rintro ⟨rfl, rfl⟩
    exact divByCharmatrixRight_mul_add_evalRight A B

/-- Right division of `charmatrix M` by `charmatrix B` yields `1` (in particular, dividing
`charmatrix B` by itself yields `1`). -/
@[simp↓]
theorem divByCharmatrixRight_charmatrix (M B : Matrix n n R) :
    (charmatrix M).divByCharmatrixRight B = 1 :=
  (mul_charmatrix_add_map_C_eq_iff (D := 1) (M := B - M).mp <| matPolyEquiv.injective <| by
    simp [matPolyEquiv_charmatrix, matPolyEquiv_map_C, sub_add_sub_cancel]).1.symm

/-- Right division of the variable matrix polynomial `diagonal (fun _ => X)` by `charmatrix B`
yields `1`. -/
@[simp]
theorem divByCharmatrixRight_diagonal_X (B : Matrix n n R) :
    (diagonal fun _ : n => (X : R[X])).divByCharmatrixRight B = 1 := by
  rw [← scalar_apply, ← charmatrix_zero, divByCharmatrixRight_charmatrix]

/-- A matrix polynomial `A` has `charmatrix B` as a right factor if and only if
`A.evalRight B = 0`. -/
theorem exists_mul_charmatrix_iff_evalRight_eq_zero (A : Matrix n n R[X]) (B : Matrix n n R) :
    (∃ D, A = D * charmatrix B) ↔ A.evalRight B = 0 := by
  refine ⟨?_, fun h => ⟨A.divByCharmatrixRight B, (divByCharmatrixRight_mul_charmatrix_eq h).symm⟩⟩
  rintro ⟨D, rfl⟩
  exact evalRight_mul_charmatrix_self D B

/-- Explicit coefficient formula for `A.divByCharmatrixRight B`. -/
theorem coeff_divByCharmatrixRight (A : Matrix n n R[X]) (B : Matrix n n R) (i j : n) (k : ℕ) :
    (A.divByCharmatrixRight B i j).coeff k =
      (∑ m ∈ Finset.Icc (k + 1) (matPolyEquiv A).natDegree,
        (matPolyEquiv A).coeff m * B ^ (m - (k + 1))) i j := by
  rw [divByCharmatrixRight, matPolyEquiv_symm_apply_coeff, coeff_divByMonicRight_X_sub_C]

/-- Dividing a matrix polynomial of nonzero degree on the right by `charmatrix B` preserves its
leading coefficient. -/
theorem leadingCoeff_matPolyEquiv_divByCharmatrixRight {A : Matrix n n R[X]} {B : Matrix n n R}
    (hA : (matPolyEquiv A).degree ≠ 0) :
    (matPolyEquiv (A.divByCharmatrixRight B)).leadingCoeff = (matPolyEquiv A).leadingCoeff := by
  rw [divByCharmatrixRight, AlgEquiv.apply_symm_apply]
  exact leadingCoeff_divByMonicRight_X_sub_C (matPolyEquiv A) hA B

/-- Dividing a monic matrix polynomial of nonzero degree on the right by `charmatrix B`
preserves monicity. -/
theorem monic_matPolyEquiv_divByCharmatrixRight {A : Matrix n n R[X]} {B : Matrix n n R}
    (hA : (matPolyEquiv A).Monic) (hdeg : (matPolyEquiv A).degree ≠ 0) :
    (matPolyEquiv (A.divByCharmatrixRight B)).Monic := by
  rw [Monic, leadingCoeff_matPolyEquiv_divByCharmatrixRight hdeg, hA.leadingCoeff]

/-- Dividing a matrix polynomial on the right by `charmatrix B` reduces its natural degree by `1`
(with truncated subtraction). -/
theorem natDegree_matPolyEquiv_divByCharmatrixRight (A : Matrix n n R[X]) (B : Matrix n n R) :
    (matPolyEquiv (A.divByCharmatrixRight B)).natDegree = (matPolyEquiv A).natDegree - 1 := by
  rcases subsingleton_or_nontrivial (Matrix n n R) with _ | _
  · simp [Subsingleton.elim (matPolyEquiv (A.divByCharmatrixRight B)) 0,
      Subsingleton.elim (matPolyEquiv A) 0]
  rw [divByCharmatrixRight, AlgEquiv.apply_symm_apply,
    natDegree_divByMonicRight _ (monic_X_sub_C B), natDegree_X_sub_C]

/-- Equal right factorizations determine both the last linear factor and its quotient when
the determinant of the first quotient is coprime to the other factor's characteristic polynomial. -/
theorem eq_of_mul_charmatrix_eq_of_isCoprime {A B : Matrix n n R[X]} {S T : Matrix n n R}
    (h : A * S.charmatrix = B * T.charmatrix) (hcop : IsCoprime A.det T.charpoly) :
    S = T ∧ A = B := by
  have hunit := isUnit_aeval_of_isCoprime (aeval_self_charpoly T) hcop.symm
  have hmul : A.det • S.charmatrix = (A.adjugate * B) * T.charmatrix := by
    have := congrArg (fun M ↦ A.adjugate * M) h
    simpa only [← mul_assoc, adjugate_mul, ← smul_eq_mul_diagonal,
      Matrix.smul_mul, Matrix.one_mul] using this
  have hzero : (T - S) * aeval T A.det = 0 := by
    have := congrArg (fun M ↦ M.evalRight T) hmul
    simpa only [evalRight_smul, evalRight_charmatrix, evalRight_mul_charmatrix_self] using this
  have hST := (sub_eq_zero.mp (hunit.mul_left_eq_zero.mp hzero)).symm
  refine ⟨hST, ?_⟩
  rw [hST] at h
  simpa only [mul_divByCharmatrixRight_cancel] using
    congrArg (fun M ↦ M.divByCharmatrixRight T) h

end CommRing

/-- Moving a monic linear factor from right to left preserves the matrix-polynomial degree. -/
theorem natDegree_matPolyEquiv_charmatrix_mul_eq {R n : Type*} [CommRing R] [Fintype n]
    [DecidableEq n] (M : Matrix n n R[X]) (B₁ B₂ : Matrix n n R) :
    (matPolyEquiv (charmatrix B₁ * M)).natDegree =
      (matPolyEquiv (M * charmatrix B₂)).natDegree := by
  rw [map_mul, map_mul, matPolyEquiv_charmatrix, matPolyEquiv_charmatrix]
  by_cases hM : matPolyEquiv M = 0
  · simp [hM]
  · have hnt : Nontrivial (Matrix n n R) :=
      ⟨⟨(matPolyEquiv M).leadingCoeff, 0, leadingCoeff_ne_zero.mpr hM⟩⟩
    rw [(monic_X_sub_C B₁).natDegree_mul' hM,
      ((monic_X_sub_C B₂).natDegree_mul_comm (matPolyEquiv M)).symm,
      (monic_X_sub_C B₂).natDegree_mul' hM, natDegree_X_sub_C, natDegree_X_sub_C]

/-- Moving a monic linear factor from right to left preserves the matrix-polynomial leading
coefficient. -/
theorem leadingCoeff_matPolyEquiv_charmatrix_mul_eq {R n : Type*} [CommRing R] [Fintype n]
    [DecidableEq n] (M : Matrix n n R[X]) (B₁ B₂ : Matrix n n R) :
    (matPolyEquiv (charmatrix B₁ * M)).leadingCoeff =
      (matPolyEquiv (M * charmatrix B₂)).leadingCoeff := by
  rw [map_mul, map_mul, matPolyEquiv_charmatrix, matPolyEquiv_charmatrix,
    leadingCoeff_monic_mul (monic_X_sub_C B₁), leadingCoeff_mul_monic (monic_X_sub_C B₂)]

end Matrix
