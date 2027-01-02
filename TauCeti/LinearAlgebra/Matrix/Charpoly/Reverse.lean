/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.RingTheory.Finiteness.Prod
public import Mathlib.RingTheory.PowerSeries.Inverse
public import TauCeti.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Data.Matrix.Block
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.LinearAlgebra.Matrix.Determinant.Pencil
import TauCeti.RingTheory.MvPowerSeries.Inverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# The reversed characteristic polynomial `det (1 - X A)` of a square matrix

For a square matrix `A` over a commutative ring, Mathlib's `Matrix.charpolyRev A` is the
determinant `det (1 - X A)`. It is the finite-dimensional case of the Fredholm determinant. In the
intended nonarchimedean setting, under suitable analytic hypotheses this extends to compact
operators on infinite-dimensional Banach spaces as a power series with constant coefficient `1`.
This file develops the finite-dimensional algebra of `det (1 - X A)` that such a theory reduces to.

In dimension `n = Fintype.card ι`, `det (1 - X A)` is the reflection `X ^ n · χ_A(1 / X)` of the
characteristic polynomial at degree `n` (`Matrix.charpolyRev_eq_reflect`). The reflection is
taken at `n` rather than at the actual degree, which is smaller when `A` is singular: for
`A = diag(a, 0)` one gets `1 - a X` in dimension two, and the zero eigenvalue is remembered only by
the dimension.

## Main results

* `Matrix.coeff_charpolyRev`: the `k`-th coefficient is `(-1) ^ k` times the sum of the `k × k`
  principal minors. In particular the constant coefficient is `1` and the coefficient in degree
  `Fintype.card ι` is `(-1) ^ Fintype.card ι * det A`.
* `Matrix.natDegree_charpolyRev_of_det_ne_zero`: if `det A ≠ 0`, then `det (1 - X A)` has degree
  exactly `Fintype.card ι`.
* `Matrix.coeff_charpolyRev_card_sub`: the coefficient in degree `Fintype.card ι - k` is the
  coefficient of `X ^ k` in the characteristic polynomial.
* `Matrix.coeff_charpolyRev_card_sub_of_mem_unitaryGroup`: for a unitary matrix, the coefficients
  in degrees `Fintype.card ι - k` and `k` are related by `(-1) ^ Fintype.card ι * det A` and `star`.
* `Matrix.mapMatrix_evalRingHom_one_sub_X_smul`: evaluating the polynomial matrix `1 - X A` at
  `X = t` gives `1 - t A`.
* `Matrix.eval_charpolyRev_eq_det_one_sub_smul`: the value of `det (1 - X A)` at `X = t` is
  `det (1 - t A)`; at `X = 1` this is `Matrix.eval_one_charpolyRev`.
* `Matrix.aeval_charpolyRev_eq_det_one_sub_smul`: the value of `det (1 - X A)` at an element `t`
  of an algebra is `det (1 - t A)`.
* `Matrix.eval_charpoly_eq_pow_mul_eval_charpolyRev`: if `t s = 1`, then
  `χ_A (t) = t ^ n det (1 - s A)`.
* `Matrix.charpolyRev_map`, `Matrix.charpolyRev_transpose`, `Matrix.charpolyRev_reindex`:
  functoriality in the coefficient ring and invariance under transposition and relabelling.
* `Matrix.map_inv_reverse_charpoly`: the power series `det (1 - X A)⁻¹` over a field commutes
  with ring homomorphisms of the coefficients.
* `Matrix.charpolyRev_smul`: `det (1 - X (c A))` is `det (1 - X A)` evaluated at `c X`.
* `Matrix.aeval_charpolyRev_eq_zero_of_mul_eq_one`: if `B A = 1`, then `B` is a root of
  `det (1 - X A)`.
* `Matrix.C_det_mul_charpolyRev_of_mul_eq_smul_one`, and its form
  `LinearMap.C_det_mul_reverse_charpoly_of_mul_eq_smul_one` for endomorphisms: if `A B = c`,
  then `det A * det (1 - X B) = (-1) ^ n * χ_A (c X)`.
* `Matrix.charpolyRev_eq_charpolyRev_iff`: for matrices of the same size, `det (1 - X A)`
  determines the characteristic polynomial and conversely.
* `Matrix.charpolyRev_fromBlocks_zero₂₁`, `Matrix.BlockTriangular.charpolyRev`: multiplicativity on
  block-triangular matrices, with `Matrix.charpolyRev_of_isUpperTriangular` and
  `Matrix.charpolyRev_diagonal` as special cases.
* `Matrix.charpolyRev_blockDiagonal'`: multiplicativity for a finite dependent family of
  diagonal blocks.
* `Matrix.coeff_adjugate_one_sub_X_smul_apply`: the `m`-th coefficient of the adjugate of
  `1 - X A` is `∑ k ∈ range (m + 1), c k • A ^ (m - k)`, where `c k` are the coefficients of
  `det (1 - X A)`.
  Thus `adjugate (1 - X A) = det (1 - X A) • (1 - X A)⁻¹` is the finite-dimensional *Fredholm
  resolvent*, whose coefficients are these polynomials in `A`.
* `Module.Basis.reverse_charpoly_of_apply`: for an endomorphism diagonal in a finite basis with
  eigenvalues `aᵢ`, the reverse of its characteristic polynomial is `∏ᵢ (1 - aᵢ X)`.
* `LinearMap.reverse_charpoly_smul_id`: `det (1 - X (c • id)) = (1 - c X) ^ rank`.
* `LinearMap.reverse_charpoly_smul` and `LinearMap.reverse_charpoly_prodMap`: the behaviour of
  `det (1 - X f)` under scaling and its multiplicativity on products of endomorphisms.
* `Matrix.charpolyRev_mul_comm`: `det (1 - X A B) = det (1 - X B A)` for rectangular matrices `A`
  and `B` of transposed shapes. Unlike `Matrix.charpoly_mul_comm'`, no power of `X` corrects for
  the different sizes of `A B` and `B A`.
* `Matrix.charpolyRev_units_conj`, `Matrix.charpolyRev_units_conj'`: conjugation by an invertible
  matrix preserves `det (1 - X A)`.

The determinant `det (1 + X A)` is `Matrix.charpolyRev (-A)`
(`Matrix.det_one_add_X_smul_eq_charpolyRev_neg`). The coefficient of `X ^ k` in it is the elementary
symmetric function of degree `k` of the eigenvalues, without a sign. The last part of this file
reads off the properties of these coefficients from those of `Matrix.charpolyRev`:

* `Matrix.coeff_det_one_add_X_smul_zero`, `Matrix.coeff_det_one_add_X_smul_card`,
  `Matrix.coeff_det_one_add_X_smul_eq_zero`: the values in degree `0` and in the top degree, and
  vanishing above the size. The coefficient in degree `1` is the trace, by Mathlib's
  `Matrix.coeff_det_one_add_X_smul_one`.
* `Matrix.coeff_det_one_add_X_smul_smul`, `Matrix.coeff_det_one_add_X_smul_map`,
  `Matrix.det_one_add_X_smul_units_conj`, `Matrix.det_one_add_X_smul_transpose`: the behaviour under
  scaling, ring homomorphisms, conjugation and transposition.
* `Matrix.coeff_det_one_add_X_smul_fromBlocks_zero₂₁`: the product formula for block
  upper-triangular matrices.
* `Matrix.two_mul_coeff_det_one_add_X_smul_eq_zero_of_odd`: twice the coefficients in odd degrees
  vanish for a skew-symmetric matrix.
* `Matrix.IsHermitian.star_coeff_det_one_add_X_smul`: the coefficients of a Hermitian matrix are
  fixed by the involution.

## References

* J.-P. Serre, *Endomorphismes complètement continus des espaces de Banach p-adiques*,
  Publ. Math. IHÉS **12** (1962), 69–85, §§3–5.
-/

public section

open Polynomial

namespace Matrix

variable {ι κ R S : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [CommRing R] [CommRing S]

/-- `det (1 - X A)` is the reflection, at the dimension `Fintype.card ι`, of the characteristic
polynomial of `A`. The reflection is at the dimension, not at the degree of `det (1 - X A)`. -/
theorem charpolyRev_eq_reflect (A : Matrix ι ι R) :
    A.charpolyRev = A.charpoly.reflect (Fintype.card ι) := by
  nontriviality R
  rw [← reverse_charpoly, reverse, charpoly_natDegree_eq_dim]

/-- The degree of `det (1 - X A)` is at most the dimension. -/
theorem natDegree_charpolyRev_le (A : Matrix ι ι R) :
    A.charpolyRev.natDegree ≤ Fintype.card ι := by
  nontriviality R
  rw [← reverse_charpoly]
  exact (reverse_natDegree_le _).trans (charpoly_natDegree_eq_dim A).le

/-- **Principal-minor expansion.** The `k`-th coefficient of `det (1 - X A)` is `(-1) ^ k` times
the sum of the `k × k` principal minors of `A`. -/
theorem coeff_charpolyRev (A : Matrix ι ι R) (k : ℕ) :
    A.charpolyRev.coeff k = (-1) ^ k * ∑ s ∈ Finset.univ.powersetCard k,
      (A.submatrix (Subtype.val : s → ι) Subtype.val).det := by
  have h : A.charpolyRev = det (1 + (X : R[X]) • (-A).map C) := by
    rw [charpolyRev, sub_eq_add_neg, Matrix.map_neg _ (map_neg C), smul_neg]
  rw [h, coeff_det_one_add_X_smul_eq_sum_minors, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  simp only [submatrix_neg, Pi.neg_apply, det_neg, Fintype.card_coe,
    (Finset.mem_powersetCard.mp hs).2]

/-- The constant coefficient of `det (1 - X A)` is `1`. -/
@[simp]
theorem coeff_charpolyRev_zero (A : Matrix ι ι R) : A.charpolyRev.coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero, eval_charpolyRev]

/-- For `k ≤ Fintype.card ι`, the coefficient of `det (1 - X A)` in degree `Fintype.card ι - k` is
the coefficient of `X ^ k` in the characteristic polynomial of `A`. -/
theorem coeff_charpolyRev_card_sub (A : Matrix ι ι R) {k : ℕ} (hk : k ≤ Fintype.card ι) :
    A.charpolyRev.coeff (Fintype.card ι - k) = A.charpoly.coeff k := by
  rw [charpolyRev_eq_reflect, coeff_reflect, revAt_le (Nat.sub_le _ _), Nat.sub_sub_self hk]

/-- The coefficient of `det (1 - X A)` in degree `Fintype.card ι` is `(-1) ^ Fintype.card ι` times
the determinant of `A`. -/
theorem coeff_charpolyRev_card (A : Matrix ι ι R) :
    A.charpolyRev.coeff (Fintype.card ι) = (-1) ^ Fintype.card ι * A.det := by
  simpa [det_eq_sign_charpoly_coeff, ← mul_assoc, ← mul_pow] using
    A.coeff_charpolyRev_card_sub (Nat.zero_le _)

/-- For a matrix with nonzero determinant, `det (1 - X A)` has degree equal to its size. -/
theorem natDegree_charpolyRev_of_det_ne_zero {A : Matrix ι ι R} (hA : A.det ≠ 0) :
    A.charpolyRev.natDegree = Fintype.card ι := by
  apply le_antisymm (natDegree_charpolyRev_le A)
  apply le_natDegree_of_ne_zero
  rw [coeff_charpolyRev_card]
  exact (isUnit_neg_one.pow _).mul_right_eq_zero.not.mpr hA

/-- **Reciprocity for unitary matrices.** For a unitary `A` and `k ≤ Fintype.card ι`, the
coefficient of `det (1 - X A)` in degree `Fintype.card ι - k` is `(-1) ^ Fintype.card ι * det A`
times the conjugate of the coefficient in degree `k`: the inverse of `A` is its conjugate
transpose, whose characteristic polynomial is the conjugate of that of `A`. -/
theorem coeff_charpolyRev_card_sub_of_mem_unitaryGroup [StarRing R] {A : Matrix ι ι R}
    (hA : A ∈ unitaryGroup ι R) {k : ℕ} (hk : k ≤ Fintype.card ι) :
    A.charpolyRev.coeff (Fintype.card ι - k) =
      (-1) ^ Fintype.card ι * A.det * star (A.charpolyRev.coeff k) := by
  have hdet : star A.det * A.det = 1 := Unitary.star_mul_self_of_mem (det_of_mem_unitary hA)
  have hinv : A⁻¹ = Aᵀ.map (starRingEnd R) := by
    rw [inv_eq_right_inv (mem_unitaryGroup_iff.mp hA), star_eq_conjTranspose]
    ext i j
    simp [starRingEnd_apply]
  have hu : IsUnit A.det := .of_mul_eq_one_right _ hdet
  have hC : (-1 : R[X]) ^ Fintype.card ι * C (Ring.inverse A.det) =
      C ((-1) ^ Fintype.card ι * star A.det) := by
    rw [← mul_one (Ring.inverse A.det), Ring.inverse_mul_eq_iff_eq_mul _ _ _ hu |>.mpr
      (by rw [mul_comm, hdet])]
    simp
  -- Compare coefficients in `charpoly A⁻¹ = (-1) ^ n (det A)⁻¹ det (1 - X A)`.
  have h := congrArg (·.coeff k) (charpoly_inv A ((isUnit_iff_isUnit_det A).mpr hu))
  simp only [hinv, charpoly_map, charpoly_transpose, coeff_map, hC, coeff_C_mul,
    ← A.coeff_charpolyRev_card_sub hk, starRingEnd_apply] at h
  simpa [mul_comm] using congrArg star h

/-- Evaluating the polynomial matrix `1 - X A` at `t` gives `1 - t A`. -/
theorem mapMatrix_evalRingHom_one_sub_X_smul (A : Matrix ι ι R) (t : R) :
    (evalRingHom t).mapMatrix (1 - (X : R[X]) • A.map C) = 1 - t • A := by
  ext i j
  simp [Matrix.one_apply, apply_ite, mul_comm (A _ _)]

/-- Evaluating `det (1 - X A)` at `X = t` gives `det (1 - t A)`. -/
theorem eval_charpolyRev_eq_det_one_sub_smul (A : Matrix ι ι R) (t : R) :
    A.charpolyRev.eval t = (1 - t • A).det := by
  simpa [charpolyRev, Matrix.map_neg, sub_eq_neg_add] using eval_det_X_add_C (-A) 1 t

/-- Evaluating `det (1 - X A)` at `X = 1` gives `det (1 - A)`. -/
@[simp]
theorem eval_one_charpolyRev (A : Matrix ι ι R) : A.charpolyRev.eval 1 = (1 - A).det := by
  rw [eval_charpolyRev_eq_det_one_sub_smul, one_smul]

/-- **Evaluating the characteristic polynomial through `det (1 - X A)`.** If `t * s = 1`, then
`det (t - A) = t ^ n det (1 - s A)` in dimension `n = Fintype.card ι`. Over a field this is
`χ_A (t) = t ^ n det (1 - t⁻¹ A)` for `t ≠ 0`. -/
theorem eval_charpoly_eq_pow_mul_eval_charpolyRev (A : Matrix ι ι R) {t s : R} (h : t * s = 1) :
    A.charpoly.eval t = t ^ Fintype.card ι * A.charpolyRev.eval s := by
  rw [eval_charpoly, eval_charpolyRev_eq_det_one_sub_smul, ← det_smul, smul_sub, smul_smul, h,
    one_smul, smul_one_eq_diagonal, scalar_apply]

/-- **The Fredholm resolvent of a matrix.** The `m`-th coefficient of the adjugate of `1 - X A`
is `∑ k ∈ range (m + 1), c k • A ^ (m - k)`, where `c k` is the `k`-th coefficient of
`det (1 - X A)`. -/
theorem coeff_adjugate_one_sub_X_smul_apply (A : Matrix ι ι R) (m : ℕ) (i j : ι) :
    ((1 - (X : R[X]) • A.map C).adjugate i j).coeff m =
      (∑ k ∈ Finset.range (m + 1), A.charpolyRev.coeff k • A ^ (m - k)) i j := by
  -- Read `(1 - X A) * adjugate (1 - X A) = det (1 - X A) • 1` as an identity of polynomials
  -- with matrix coefficients and compare coefficients: `P (n + 1) = c (n + 1) • 1 + A * P n`.
  set P := matPolyEquiv (1 - (X : R[X]) • A.map C).adjugate
  have hP : (1 - X * Polynomial.C A) * P = A.charpolyRev.map (algebraMap R (Matrix ι ι R)) := by
    have h := congrArg matPolyEquiv (mul_adjugate (1 - (X : R[X]) • A.map C))
    rwa [map_mul, map_sub, map_one, matPolyEquiv_map_smul, matPolyEquiv_map_C, map_X,
      matPolyEquiv_smul_one, ← charpolyRev] at h
  have hsum : P.coeff m = ∑ k ∈ Finset.range (m + 1), A.charpolyRev.coeff k • A ^ (m - k) := by
    induction m with
    | zero =>
      simpa [sub_mul, mul_assoc, coeff_C_mul, coeff_map] using
        congrArg (fun p : (Matrix ι ι R)[X] ↦ p.coeff 0) hP
    | succ n ih =>
      have h := congrArg (fun p : (Matrix ι ι R)[X] ↦ p.coeff (n + 1)) hP
      simp only [sub_mul, one_mul, mul_assoc, coeff_sub, coeff_X_mul, coeff_C_mul, coeff_map,
        Algebra.algebraMap_eq_smul_one, sub_eq_iff_eq_add] at h
      rw [h, ih, TauCeti.sum_range_succ_smul_pow_sub]
  rw [← hsum, matPolyEquiv_coeff_apply]

/-- The reversed characteristic polynomial after deleting row and column `j` is the
`j`-th diagonal entry of the adjugate of `1 - X A`. -/
theorem charpolyRev_submatrix_ne (A : Matrix ι ι R) (j : ι) :
    (A.submatrix ((↑) : {i // i ≠ j} → ι) (↑)).charpolyRev =
      (1 - (X : R[X]) • A.map C).adjugate j j := by
  rw [adjugate_apply_self_eq_det_submatrix, charpolyRev]
  simp only [submatrix_sub, Pi.sub_apply, submatrix_one _ Subtype.val_injective,
    submatrix_smul, Pi.smul_apply, submatrix_map]

/-- In each column of the adjugate of `1 - X A`, multiplying the degree-`k` coefficient
by `A` gives the next coefficient up to a correction on the diagonal. -/
theorem coeff_adjugate_one_sub_X_smul_succ_apply (A : Matrix ι ι R) (k : ℕ) (i j : ι) :
    ((1 - (X : R[X]) • A.map C).adjugate i j).coeff (k + 1) =
      (if i = j then A.charpolyRev.coeff (k + 1) else 0) +
        ∑ t, A i t * ((1 - (X : R[X]) • A.map C).adjugate t j).coeff k := by
  simp only [coeff_adjugate_one_sub_X_smul_apply, TauCeti.sum_range_succ_smul_pow_sub,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, mul_ite, mul_one,
    mul_zero, Matrix.mul_apply]

/-- The coefficients of `det (1 - X A)` above the dimension vanish. -/
theorem coeff_charpolyRev_eq_zero (A : Matrix ι ι R) {k : ℕ} (hk : Fintype.card ι < k) :
    A.charpolyRev.coeff k = 0 :=
  coeff_eq_zero_of_natDegree_lt ((natDegree_charpolyRev_le A).trans_lt hk)

/-- `det (1 - X A)` commutes with ring homomorphisms of the coefficients. -/
theorem charpolyRev_map (A : Matrix ι ι R) (f : R →+* S) :
    (A.map f).charpolyRev = A.charpolyRev.map f := by
  rw [charpolyRev, charpolyRev, ← coe_mapRingHom, RingHom.map_det]
  congr 1
  ext i j
  by_cases h : i = j <;> simp [h]

/-- The power series `det (1 - X A)⁻¹` commutes with ring homomorphisms between fields of
coefficients. -/
theorem map_inv_reverse_charpoly {k l : Type*} [Field k] [Field l] (A : Matrix ι ι k)
    (f : k →+* l) :
    PowerSeries.map f (A.charpoly.reverse : PowerSeries k)⁻¹ =
      ((A.map f).charpoly.reverse : PowerSeries l)⁻¹ := by
  rw [PowerSeries.map_inv, ← Polynomial.polynomial_map_coe, reverse_charpoly, reverse_charpoly,
    charpolyRev_map]

/-- Evaluating `det (1 - X A)` at an element `t` of an `R`-algebra gives `det (1 - t A)`. -/
theorem aeval_charpolyRev_eq_det_one_sub_smul {T : Type*} [CommRing T] [Algebra R T]
    (A : Matrix ι ι R) (t : T) :
    aeval t A.charpolyRev = (1 - t • A.map (algebraMap R T)).det := by
  rw [aeval_def, eval₂_eq_eval_map, ← charpolyRev_map, eval_charpolyRev_eq_det_one_sub_smul]

/-- Scaling `A` by `c` rescales the variable of `det (1 - X A)`: `det (1 - X (c A))` is
`det (1 - X A)` evaluated at `c X`. -/
theorem charpolyRev_smul (c : R) (A : Matrix ι ι R) :
    (c • A).charpolyRev = A.charpolyRev.comp (C c * X) := by
  rw [charpolyRev, charpolyRev, ← coe_compRingHom_apply, RingHom.map_det]
  congr 1
  refine Matrix.ext fun i j ↦ ?_
  by_cases h : i = j <;> simp [h] <;> ring

/-- **Cayley–Hamilton for the inverse.** If `B A = 1`, then `B` is a root of `det (1 - X A)`.
Indeed `det (1 - X A)` is a unit multiple of the characteristic polynomial of `B = A⁻¹`. -/
theorem aeval_charpolyRev_eq_zero_of_mul_eq_one {A B : Matrix ι ι R} (h : B * A = 1) :
    aeval B A.charpolyRev = 0 := by
  have hA : IsUnit A := ⟨⟨A, B, mul_eq_one_comm.1 h, h⟩, rfl⟩
  have hdet := Ring.mul_inverse_cancel _ ((isUnit_iff_isUnit_det A).1 hA)
  have hsq : ((-1 : R) ^ Fintype.card ι) * (-1) ^ Fintype.card ι = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have hu : C ((-1) ^ Fintype.card ι * A.det) * ((-1) ^ Fintype.card ι * C (Ring.inverse A.det))
      = (1 : R[X]) := by
    have h' : (-1) ^ Fintype.card ι * A.det * ((-1) ^ Fintype.card ι * Ring.inverse A.det) = 1 := by
      linear_combination (-1 : R) ^ Fintype.card ι * (-1) ^ Fintype.card ι * hdet + hsq
    calc _ = C ((-1) ^ Fintype.card ι * A.det * ((-1) ^ Fintype.card ι * Ring.inverse A.det)) := by
          simp only [map_mul, map_pow, map_neg, map_one]
      _ = 1 := by rw [h', C_1]
  -- `A.charpolyRev` is the unit `C ((-1) ^ n * det A)` times the characteristic polynomial of `B`
  have hrev : A.charpolyRev = C ((-1) ^ Fintype.card ι * A.det) * B.charpoly := by
    rw [← inv_eq_left_inv h, charpoly_inv A hA]
    linear_combination (-A.charpolyRev) * hu
  rw [hrev, map_mul, aeval_self_charpoly, mul_zero]

/-- **`det (1 - X B)` for a multiple of an inverse.** If `A B = c`, then
`det A * det (1 - X B) = (-1) ^ n * χ_A (c X)` for `n = Fintype.card ι`, since multiplying
`1 - X B` on the left by `A` gives `A - c X`. No invertibility of `c` or `A` is assumed; for
`c = 1` this recovers `det (1 - X A⁻¹)` from the characteristic polynomial of `A`. -/
theorem C_det_mul_charpolyRev_of_mul_eq_smul_one {A B : Matrix ι ι R} {c : R}
    (h : A * B = c • 1) :
    C A.det * B.charpolyRev = (-1) ^ Fintype.card ι * A.charpoly.comp (C c * X) := by
  have hAB : A.map C * B.map C = c • (1 : Matrix ι ι R[X]) := by
    rw [← Matrix.map_mul, h]
    ext i j
    by_cases hij : i = j <;> simp [hij, smul_eq_C_mul]
  -- substituting `c X` for `X` in the characteristic matrix of `A` gives `-(A (1 - X B))`
  have hA : (compRingHom (C c * X)).mapMatrix A.charmatrix =
      -(A.map C * (1 - (X : R[X]) • B.map C)) := by
    rw [mul_sub, mul_one, mul_smul_comm, hAB]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [charmatrix_apply_eq, smul_eq_C_mul]
    · simp [hij]
  rw [charpoly, ← coe_compRingHom_apply, RingHom.map_det _ A.charmatrix, hA, det_neg, det_mul,
    charpolyRev, RingHom.map_det C A]
  -- the two signs `(-1) ^ n` cancel
  simp [← mul_assoc, ← mul_pow]

/-- `det (1 - X A)` is unchanged by transposition. -/
@[simp]
theorem charpolyRev_transpose (A : Matrix ι ι R) : Aᵀ.charpolyRev = A.charpolyRev := by
  rw [charpolyRev_eq_reflect, charpolyRev_eq_reflect, charpoly_transpose]

/-- `det (1 - X A)` is unchanged by relabelling the rows and columns simultaneously. -/
theorem charpolyRev_reindex (e : ι ≃ κ) (A : Matrix ι ι R) :
    (reindex e e A).charpolyRev = A.charpolyRev := by
  rw [charpolyRev_eq_reflect, charpolyRev_eq_reflect, charpoly_reindex, Fintype.card_congr e]

/-- For square matrices of the same size, `det (1 - X A) = det (1 - X B)` if and only if `A` and
`B` have the same characteristic polynomial. -/
theorem charpolyRev_eq_charpolyRev_iff {A : Matrix ι ι R} {B : Matrix κ κ R}
    (h : Fintype.card ι = Fintype.card κ) :
    A.charpolyRev = B.charpolyRev ↔ A.charpoly = B.charpoly := by
  rw [charpolyRev_eq_reflect, charpolyRev_eq_reflect, h]
  exact ⟨fun h' ↦ by simpa using congrArg (reflect (Fintype.card κ)) h', fun h' ↦ h' ▸ rfl⟩

/-- `det (1 - X A)` of an empty matrix is `1`. -/
@[simp]
theorem charpolyRev_isEmpty [IsEmpty ι] (A : Matrix ι ι R) : A.charpolyRev = 1 := by
  simp [charpolyRev]

/-- `det (1 - X · 0)` is `1` in every dimension. -/
@[simp]
theorem charpolyRev_zero : (0 : Matrix ι ι R).charpolyRev = 1 := by
  simp [charpolyRev]

/-- `det (1 - X A)` of a diagonal matrix is the product of the linear factors `1 - d i X`. -/
theorem charpolyRev_diagonal (d : ι → R) :
    (diagonal d).charpolyRev = ∏ i, (1 - C (d i) * X) := by
  rw [charpolyRev, diagonal_map (map_zero C), ← diagonal_smul, ← diagonal_one, diagonal_sub,
    det_diagonal]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [Pi.smul_apply, smul_eq_mul, mul_comm]

/-- **Cyclicity.** `det (1 - X A B) = det (1 - X B A)` for rectangular matrices `A` and `B` of
transposed shapes. -/
theorem charpolyRev_mul_comm (A : Matrix ι κ R) (B : Matrix κ ι R) :
    (A * B).charpolyRev = (B * A).charpolyRev := by
  rw [charpolyRev, charpolyRev, Matrix.map_mul, Matrix.map_mul, ← smul_mul,
    det_one_sub_mul_comm, Matrix.mul_smul]

/-- Conjugation by an invertible matrix preserves `det (1 - X A)`. -/
@[simp]
theorem charpolyRev_units_conj (M : (Matrix ι ι R)ˣ) (N : Matrix ι ι R) :
    (M.val * N * M.val⁻¹).charpolyRev = N.charpolyRev := by
  rw [charpolyRev_mul_comm, ← mul_assoc]
  simp

/-- Conjugation by an invertible matrix preserves `det (1 - X A)`. -/
@[simp]
theorem charpolyRev_units_conj' (M : (Matrix ι ι R)ˣ) (N : Matrix ι ι R) :
    (M.val⁻¹ * N * M.val).charpolyRev = N.charpolyRev := by
  simpa using charpolyRev_units_conj M⁻¹ N

/-- **Block-triangular multiplicativity.** `det (1 - X A)` of a block upper-triangular matrix is the
product over its diagonal blocks. -/
@[simp]
theorem charpolyRev_fromBlocks_zero₂₁ (A : Matrix ι ι R) (B : Matrix ι κ R) (D : Matrix κ κ R) :
    (fromBlocks A B 0 D).charpolyRev = A.charpolyRev * D.charpolyRev := by
  simp only [charpolyRev, fromBlocks_map, Matrix.map_zero _ (map_zero C), fromBlocks_smul,
    smul_zero, ← fromBlocks_one, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add, neg_zero,
    add_zero, det_fromBlocks_zero₂₁]

/-- `det (1 - X A)` of a block lower-triangular matrix is the product over its diagonal blocks. -/
@[simp]
theorem charpolyRev_fromBlocks_zero₁₂ (A : Matrix ι ι R) (C' : Matrix κ ι R) (D : Matrix κ κ R) :
    (fromBlocks A 0 C' D).charpolyRev = A.charpolyRev * D.charpolyRev := by
  rw [← charpolyRev_transpose, fromBlocks_transpose, transpose_zero,
    charpolyRev_fromBlocks_zero₂₁, charpolyRev_transpose, charpolyRev_transpose]

/-- `det (1 - X A)` of a finite dependent block-diagonal matrix is the product of the
reversed characteristic polynomials of its blocks. Empty blocks contribute the factor `1`. -/
@[simp]
theorem charpolyRev_blockDiagonal' {o : Type*} {m : o → Type*} [Fintype o] [DecidableEq o]
    [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)] (A : ∀ i, Matrix (m i) (m i) R) :
    (blockDiagonal' A).charpolyRev = ∏ i, (A i).charpolyRev := by
  rw [charpolyRev, blockDiagonal'_map _ _ (map_zero C), ← blockDiagonal'_smul,
    ← blockDiagonal'_one, ← blockDiagonal'_sub, det_blockDiagonal']
  simp only [Pi.sub_apply, Pi.one_apply, Pi.smul_apply, charpolyRev]

/-- A finite compression of a dependent block-diagonal matrix factors over the compressed
blocks. The block at `i` is restricted to the coordinates of the compression lying over `i`. -/
@[simp]
theorem charpolyRev_submatrix_blockDiagonal' {o : Type*} {m : o → Type*}
    [Fintype o] [DecidableEq o] [∀ i, DecidableEq (m i)] (A : ∀ i, Matrix (m i) (m i) R)
    (S : Finset (Σ i, m i)) :
    ((blockDiagonal' A).submatrix (Subtype.val : S → Σ i, m i) Subtype.val).charpolyRev =
      ∏ i, ((A i).submatrix
        (Subtype.val : S.preimage (Sigma.mk i) sigma_mk_injective.injOn → m i)
        Subtype.val).charpolyRev := by
  classical
  let fiber := fun i ↦ S.preimage (Sigma.mk i) sigma_mk_injective.injOn
  let e : (Σ i, fiber i) ≃ S := {
    toFun x := ⟨⟨x.1, x.2.val⟩, Finset.mem_preimage.mp x.2.property⟩
    invFun x := ⟨x.val.1, ⟨x.val.2, Finset.mem_preimage.mpr x.property⟩⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  let restrict (i : o) : fiber i → m i := Subtype.val
  -- Seen through `e`, the inclusion of `S` is the fibrewise inclusion `Sigma.map id restrict`.
  have he : Subtype.val ∘ ⇑e = Sigma.map id restrict := by
    funext ⟨_, _⟩
    rfl
  rw [← charpolyRev_reindex e.symm, reindex_apply, submatrix_submatrix, Equiv.symm_symm, he,
    submatrix_blockDiagonal'_sigmaMap A Function.injective_id restrict restrict,
    charpolyRev_blockDiagonal']
  simp only [id_eq, restrict, fiber]

omit [Fintype ι] [Fintype κ] in
/-- Compressing an upper block-triangular matrix to a disjoint sum of finite coordinate sets
gives the product of the reversed characteristic polynomials of its diagonal compressions. -/
@[simp]
theorem charpolyRev_submatrix_fromBlocks_zero₂₁
    (A : Matrix ι ι R) (B : Matrix ι κ R) (D : Matrix κ κ R)
    (s : Finset ι) (t : Finset κ) :
    ((fromBlocks A B 0 D).submatrix
      (Subtype.val : s.disjSum t → ι ⊕ κ) Subtype.val).charpolyRev =
      (A.submatrix (Subtype.val : s → ι) Subtype.val).charpolyRev *
        (D.submatrix (Subtype.val : t → κ) Subtype.val).charpolyRev := by
  let e : s.disjSum t ≃ s ⊕ t :=
    Equiv.subtypeSum.trans (Equiv.sumCongr
      (Equiv.subtypeEquivRight fun _ ↦ Finset.inl_mem_disjSum)
      (Equiv.subtypeEquivRight fun _ ↦ Finset.inr_mem_disjSum))
  rw [← charpolyRev_reindex e]
  have hmatrix : reindex e e ((fromBlocks A B 0 D).submatrix
      (Subtype.val : s.disjSum t → ι ⊕ κ) Subtype.val) =
      fromBlocks (A.submatrix Subtype.val Subtype.val)
        (B.submatrix Subtype.val Subtype.val) 0 (D.submatrix Subtype.val Subtype.val) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> rfl
  rw [hmatrix, charpolyRev_fromBlocks_zero₂₁]

/-- `det (1 - X A)` of a block-triangular matrix is the product of `det (1 - X A_a)` over its
diagonal blocks `A_a`. -/
theorem BlockTriangular.charpolyRev {α : Type*} [LinearOrder α] {b : ι → α} {A : Matrix ι ι R}
    (h : A.BlockTriangular b) :
    A.charpolyRev = ∏ a ∈ Finset.univ.image b, (A.toSquareBlock b a).charpolyRev := by
  have h' : (1 - (X : R[X]) • A.map C).BlockTriangular b :=
    blockTriangular_one.sub fun i j hij ↦ by simp [h hij]
  rw [Matrix.charpolyRev, h'.det]
  refine Finset.prod_congr rfl fun a _ ↦ congrArg det ?_
  ext i j
  simp [toSquareBlock_def, Matrix.one_apply, Subtype.ext_iff]

/-- `det (1 - X A)` of an upper-triangular matrix is the product of the factors `1 - A i i X`. -/
theorem charpolyRev_of_isUpperTriangular [LinearOrder ι] {A : Matrix ι ι R}
    (h : A.IsUpperTriangular) : A.charpolyRev = ∏ i, (1 - C (A i i) * X) := by
  have h' : (1 - (X : R[X]) • A.map C).IsUpperTriangular :=
    blockTriangular_one.sub fun i j hij ↦ by simp [h hij]
  rw [Matrix.charpolyRev, det_of_isUpperTriangular h']
  exact Finset.prod_congr rfl fun i _ ↦ by simp [mul_comm (X : R[X])]

/-! ### Coefficients of `det (1 + X A)` -/

/-- `det (1 + X A)` is the reversed characteristic polynomial of `-A`. -/
theorem det_one_add_X_smul_eq_charpolyRev_neg (A : Matrix ι ι R) :
    det (1 + (X : R[X]) • A.map C) = (-A).charpolyRev := by
  rw [charpolyRev, Matrix.map_neg _ (map_neg C), smul_neg, sub_neg_eq_add]

/-- The constant coefficient of `det (1 + X A)` is `1`. -/
@[simp]
theorem coeff_det_one_add_X_smul_zero (A : Matrix ι ι R) :
    (det (1 + (X : R[X]) • A.map C)).coeff 0 = 1 := by
  rw [det_one_add_X_smul_eq_charpolyRev_neg, coeff_charpolyRev_zero]

/-- The coefficient of `det (1 + X A)` in degree the size of `A` is the determinant of `A`. -/
theorem coeff_det_one_add_X_smul_card (A : Matrix ι ι R) :
    (det (1 + (X : R[X]) • A.map C)).coeff (Fintype.card ι) = A.det := by
  rw [det_one_add_X_smul_eq_charpolyRev_neg, coeff_charpolyRev_card, det_neg, ← mul_assoc,
    ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

/-- The coefficients of `det (1 + X A)` vanish above the size of `A`. -/
theorem coeff_det_one_add_X_smul_eq_zero (A : Matrix ι ι R) {k : ℕ} (hk : Fintype.card ι < k) :
    (det (1 + (X : R[X]) • A.map C)).coeff k = 0 := by
  rw [det_one_add_X_smul_eq_charpolyRev_neg, coeff_charpolyRev_eq_zero _ hk]

/-- Scaling `A` by `c` multiplies the coefficient of `X ^ k` in `det (1 + X A)` by `c ^ k`. -/
theorem coeff_det_one_add_X_smul_smul (c : R) (A : Matrix ι ι R) (k : ℕ) :
    (det (1 + (X : R[X]) • (c • A).map C)).coeff k =
      c ^ k * (det (1 + (X : R[X]) • A.map C)).coeff k := by
  rw [det_one_add_X_smul_eq_charpolyRev_neg, det_one_add_X_smul_eq_charpolyRev_neg, ← smul_neg,
    charpolyRev_smul, comp_C_mul_X_coeff, mul_comm]

/-- `det (1 + X A)` is unchanged when `A` is conjugated by an invertible matrix. -/
theorem det_one_add_X_smul_units_conj (M : (Matrix ι ι R)ˣ) (A : Matrix ι ι R) :
    det (1 + (X : R[X]) • (M.val * A * M.val⁻¹).map C) = det (1 + (X : R[X]) • A.map C) := by
  rw [det_one_add_X_smul_eq_charpolyRev_neg, det_one_add_X_smul_eq_charpolyRev_neg,
    ← charpolyRev_units_conj M (-A), Matrix.mul_neg, Matrix.neg_mul]

/-- `det (1 + X A)` is unchanged when `A` is transposed. -/
theorem det_one_add_X_smul_transpose (A : Matrix ι ι R) :
    det (1 + (X : R[X]) • Aᵀ.map C) = det (1 + (X : R[X]) • A.map C) := by
  rw [det_one_add_X_smul_eq_charpolyRev_neg, det_one_add_X_smul_eq_charpolyRev_neg,
    ← transpose_neg, charpolyRev_transpose]

/-- The coefficients of `det (1 + X A)` commute with ring homomorphisms. -/
theorem coeff_det_one_add_X_smul_map (f : R →+* S) (A : Matrix ι ι R) (k : ℕ) :
    (det (1 + (X : S[X]) • (A.map f).map C)).coeff k =
      f ((det (1 + (X : R[X]) • A.map C)).coeff k) := by
  rw [det_one_add_X_smul_eq_charpolyRev_neg, det_one_add_X_smul_eq_charpolyRev_neg,
    ← Matrix.map_neg _ (map_neg f), charpolyRev_map, coeff_map]

/-- **The product formula**: for a block upper-triangular matrix `M` with diagonal blocks `A` and
`D`, the coefficient of `X ^ k` in `det (1 + X M)` is the sum over `i + j = k` of the products of
the coefficients of `X ^ i` in `det (1 + X A)` and of `X ^ j` in `det (1 + X D)`. -/
theorem coeff_det_one_add_X_smul_fromBlocks_zero₂₁ (A : Matrix ι ι R) (B : Matrix ι κ R)
    (D : Matrix κ κ R) (k : ℕ) :
    (det (1 + (X : R[X]) • (fromBlocks A B 0 D).map C)).coeff k =
      ∑ p ∈ Finset.antidiagonal k, (det (1 + (X : R[X]) • A.map C)).coeff p.1 *
        (det (1 + (X : R[X]) • D.map C)).coeff p.2 := by
  rw [det_one_add_X_smul_eq_charpolyRev_neg, det_one_add_X_smul_eq_charpolyRev_neg,
    det_one_add_X_smul_eq_charpolyRev_neg, fromBlocks_neg, neg_zero,
    charpolyRev_fromBlocks_zero₂₁, coeff_mul]

/-- For a skew-symmetric matrix, twice the coefficient of `det (1 + X A)` in an odd degree is
zero. -/
theorem two_mul_coeff_det_one_add_X_smul_eq_zero_of_odd {A : Matrix ι ι R} (hA : Aᵀ = -A) {k : ℕ}
    (hk : Odd k) : 2 * (det (1 + (X : R[X]) • A.map C)).coeff k = 0 := by
  have h := congrArg (fun p : R[X] ↦ p.coeff k) (det_one_add_X_smul_transpose A)
  have h' := coeff_det_one_add_X_smul_smul (-1) A k
  rw [neg_one_smul, ← hA, hk.neg_one_pow, neg_one_mul] at h'
  rw [two_mul]
  nth_rw 1 [← h]
  rw [h', neg_add_cancel]

/-- The coefficients of `det (1 + X A)` for a Hermitian matrix `A` are fixed by the involution. -/
theorem IsHermitian.star_coeff_det_one_add_X_smul [StarRing R] {A : Matrix ι ι R}
    (hA : A.IsHermitian) (k : ℕ) :
    star ((det (1 + (X : R[X]) • A.map C)).coeff k) =
      (det (1 + (X : R[X]) • A.map C)).coeff k := by
  have h : A.map (starRingEnd R) = Aᵀ := by
    ext i j
    rw [map_apply, starRingEnd_apply, transpose_apply, hA.apply]
  rw [← starRingEnd_apply, ← coeff_det_one_add_X_smul_map, h, det_one_add_X_smul_transpose]

end Matrix

namespace Module.Basis

variable {κ R M : Type*} [Fintype κ] [CommRing R] [AddCommGroup M] [Module R M] [Module.Free R M]
  [Module.Finite R M]

/-- **`det(1 - X f)` of an endomorphism diagonal in a finite basis** is the product of the linear
factors `1 - aᵢ X` over its eigenvalues `aᵢ`. -/
theorem reverse_charpoly_of_apply (b : Basis κ R M) (f : M →ₗ[R] M) (a : κ → R)
    (hf : ∀ i, f (b i) = a i • b i) :
    f.charpoly.reverse = ∏ i, (1 - C (a i) * X) := by
  classical
  rw [← LinearMap.charpoly_toMatrix f b, Matrix.reverse_charpoly,
    (b.toMatrix_eq_diagonal_iff b f a).2 hf, Matrix.charpolyRev_diagonal]

end Module.Basis

namespace LinearMap

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module.Free R M]
  [Module.Finite R M]

/-- If an endomorphism has nonzero determinant, its reversed characteristic polynomial has
degree equal to the rank of the module. -/
theorem natDegree_reverse_charpoly_of_det_ne_zero {f : Module.End R M} (hf : f.det ≠ 0) :
    f.charpoly.reverse.natDegree = Module.finrank R M := by
  have : Nontrivial R := ⟨⟨f.det, 0, hf⟩⟩
  let b := Module.Free.chooseBasis R M
  rw [← charpoly_toMatrix f b, Matrix.reverse_charpoly, Module.finrank_eq_card_chooseBasisIndex]
  exact Matrix.natDegree_charpolyRev_of_det_ne_zero (by rwa [det_toMatrix])

/-- The polynomial `det (1 - X f)` of the scalar endomorphism `f = c • id` of a finite free module
is `(1 - c X) ^ rank`. -/
theorem reverse_charpoly_smul_id (c : R) :
    (c • LinearMap.id : Module.End R M).charpoly.reverse = (1 - C c * X) ^ Module.finrank R M := by
  nontriviality R
  rw [(Module.Free.chooseBasis R M).reverse_charpoly_of_apply _ (fun _ ↦ c) (by simp),
    Finset.prod_const, Finset.card_univ, Module.finrank_eq_card_chooseBasisIndex]

/-- Scaling `f` by `c` rescales the variable of `det (1 - X f)`: `det (1 - X (c f))` is
`det (1 - X f)` evaluated at `c X`. -/
theorem reverse_charpoly_smul (c : R) (f : Module.End R M) :
    (c • f).charpoly.reverse = f.charpoly.reverse.comp (C c * X) := by
  let b := Module.Free.chooseBasis R M
  rw [← charpoly_toMatrix (c • f) b, ← charpoly_toMatrix f b, Matrix.reverse_charpoly,
    Matrix.reverse_charpoly, map_smul, Matrix.charpolyRev_smul]

/-- The polynomial `det (1 - X (f × g))` of a product of endomorphisms is the product of
`det (1 - X f)` and `det (1 - X g)`. -/
theorem reverse_charpoly_prodMap {N : Type*} [AddCommGroup N] [Module R N] [Module.Free R N]
    [Module.Finite R N] (f : Module.End R M) (g : Module.End R N) :
    (f.prodMap g).charpoly.reverse = f.charpoly.reverse * g.charpoly.reverse := by
  nontriviality R
  rw [charpoly_prodMap, reverse_mul (by simp [f.charpoly_monic.leadingCoeff,
    g.charpoly_monic.leadingCoeff])]

/-- **`det (1 - X g)` for a multiple of an inverse.** If `f g = c` for endomorphisms of a finite
free module of rank `n`, then `det f * det (1 - X g) = (-1) ^ n * χ_f (c X)`. -/
theorem C_det_mul_reverse_charpoly_of_mul_eq_smul_one {f g : Module.End R M} {c : R}
    (h : f * g = c • 1) :
    C (LinearMap.det f) * g.charpoly.reverse =
      (-1) ^ Module.finrank R M * f.charpoly.comp (C c * X) := by
  nontriviality R
  let b := Module.Free.chooseBasis R M
  rw [← charpoly_toMatrix f b, ← charpoly_toMatrix g b, Matrix.reverse_charpoly, ← det_toMatrix b,
    Matrix.C_det_mul_charpolyRev_of_mul_eq_smul_one (by rw [← toMatrix_mul, h, map_smul,
      toMatrix_one]), Module.finrank_eq_card_chooseBasisIndex]

end LinearMap
