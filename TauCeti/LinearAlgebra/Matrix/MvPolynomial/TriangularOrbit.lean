/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.LinearAlgebra.Matrix.Triangular
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.MvPolynomial.DeterminantalIdeal
import TauCeti.LinearAlgebra.Matrix.LDU
import TauCeti.Order.Fin.Basic

/-!
# Polynomial identities on the open triangular orbit of a rectangular matrix

Invertible lower and upper triangular matrices act on rectangular matrices by left and right
multiplication. The orbit of the rectangular identity determines all polynomials over an
infinite field. To see this, test on initial rectangular blocks of square matrices with
nonzero leading principal minors and use the square `LDU` factorization.
-/

public section

open Matrix
open scoped MatrixGroups

namespace MvPolynomial

/-- Agreement on square matrices with all leading principal minors nonzero implies equality
of polynomials in the matrix entries. -/
theorem eq_of_eval_eq_on_leadingMinors_ne_zero {ι R : Type*} [Fintype ι] [LinearOrder ι]
    [CommRing R] [IsDomain R] [Infinite R] {p q : MvPolynomial (ι × ι) R}
    (h : ∀ M : Matrix ι ι R, (∀ i, (M.toSquareBlockProp fun j ↦ j ≤ i).det ≠ 0) →
      eval (fun ij ↦ M ij.1 ij.2) p = eval (fun ij ↦ M ij.1 ij.2) q) : p = q := by
  classical
  let d : MvPolynomial (ι × ι) R := ∏ i : ι,
    mvPolynomialMinor R (Subtype.val : {j // j ≤ i} → ι) Subtype.val
  have hd (M : Matrix ι ι R) :
      eval (fun ij ↦ M ij.1 ij.2) d = ∏ i, (M.toSquareBlockProp fun j ↦ j ≤ i).det := by
    simp only [d, ← aeval_eq_eval, map_prod, aeval_mvPolynomialMinor,
      toSquareBlockProp_eq_submatrix]
  have hd₀ : d ≠ 0 := by
    intro hz
    have he := hd (1 : Matrix ι ι R)
    simp [hz, toSquareBlockProp_eq_submatrix, submatrix_one, Subtype.val_injective] at he
  apply mul_left_cancel₀ hd₀
  apply MvPolynomial.funext
  intro x
  let M : Matrix ι ι R := Matrix.of fun i j ↦ x (i, j)
  have hx : (fun ij : ι × ι ↦ M ij.1 ij.2) = x := by
    funext ⟨i, j⟩
    rfl
  simp only [map_mul]
  by_cases hdx : eval x d = 0
  · simp [hdx]
  · have hM : ∀ i, (M.toSquareBlockProp fun j ↦ j ≤ i).det ≠ 0 := by
      have hprod : (∏ i, (M.toSquareBlockProp fun j ↦ j ≤ i).det) ≠ 0 := by
        rwa [← hd M, hx]
      exact fun i ↦ Finset.prod_ne_zero_iff.mp hprod i (Finset.mem_univ i)
    rw [← hx, h M hM]

/-- Agreement at every matrix `L * J * U` implies equality of polynomials, where `J` is the
rectangular identity and `L`, `U` are invertible lower and upper triangular matrices. -/
theorem eq_of_eval_eq_on_triangularOrbit {K : Type*} [Field K] [Infinite K] {m n : ℕ}
    {p q : MvPolynomial (Fin m × Fin n) K}
    (h : ∀ (L : GL (Fin m) K) (U : GL (Fin n) K),
      let A : Matrix (Fin m) (Fin m) K := L
      let B : Matrix (Fin n) (Fin n) K := U
      A.IsLowerTriangular → B.IsUpperTriangular →
      let J : Matrix (Fin m) (Fin n) K := Matrix.of fun i j ↦ if i.val = j.val then 1 else 0
      let M := A * J * B
      eval (fun ij ↦ M ij.1 ij.2) p = eval (fun ij ↦ M ij.1 ij.2) q) :
    p = q := by
  let r := Fin.castLEEmb (le_max_left m n)
  let c := Fin.castLEEmb (le_max_right m n)
  let f : Fin m × Fin n ↪ Fin (max m n) × Fin (max m n) := r.prodMap c
  apply (rename_injective (R := K) f f.injective)
  apply eq_of_eval_eq_on_leadingMinors_ne_zero
  intro M hM
  obtain ⟨L, D, U, hL, _, hD, hU, hDdet, rfl⟩ :=
    (Matrix.exists_blockLDU_iff (b := id) M).mp fun i ↦ isUnit_iff_ne_zero.mpr (hM i)
  have hLD : (L * D).IsLowerTriangular := fun i j hij ↦
    (hL.blockTriangular.mul hD) (i := i) (j := j) (OrderDual.toDual_lt_toDual.mpr hij)
  have hUt : U.IsUpperTriangular := hU.blockTriangular
  have hLDdet : (L * D).det ≠ 0 := by
    simpa [det_mul, hL.det_eq_one] using hDdet.ne_zero
  have hUdet : U.det ≠ 0 := by simp [hU.det_eq_one]
  have hLr : ((L * D).submatrix r r).IsLowerTriangular :=
    fun _ _ hij ↦ hLD (Fin.strictMono_castLE (le_max_left m n) hij)
  have hUc : (U.submatrix c c).IsUpperTriangular :=
    hUt.submatrix_of_strictMono (Fin.strictMono_castLE (le_max_right m n))
  have hLr' : ((L * D).submatrix r r).det ≠ 0 := hLr.det_ne_zero_iff.mpr fun i ↦
    hLD.det_ne_zero_iff.mp hLDdet (r i)
  have hUc' : (U.submatrix c c).det ≠ 0 := hUc.det_ne_zero_iff.mpr fun i ↦
    hUt.det_ne_zero_iff.mp hUdet (c i)
  have hblock := submatrix_mul_mul_of_isLowerTriangular_of_isUpperTriangular
    (1 : Matrix (Fin (max m n)) (Fin (max m n)) K) hLD hUt r c
    (Fin.isLowerSet_range_castLE (le_max_left m n))
    (Fin.isLowerSet_range_castLE (le_max_right m n))
  have hJ : (1 : Matrix (Fin (max m n)) (Fin (max m n)) K).submatrix r c =
      Matrix.of (fun i j ↦ if i.val = j.val then 1 else 0) := by
    ext i j
    simp [r, c, Matrix.one_apply, Fin.ext_iff]
  simp only [Matrix.mul_one, hJ] at hblock
  have heval := h (GeneralLinearGroup.mkOfDetNeZero _ hLr')
    (GeneralLinearGroup.mkOfDetNeZero _ hUc') hLr hUc
  simpa only [GeneralLinearGroup.val_mkOfDetNeZero, eval_rename, f, Function.comp_def,
    Function.Embedding.coe_prodMap, Prod.map_fst, Prod.map_snd, ← hblock, submatrix_apply] using
    heval

end MvPolynomial
