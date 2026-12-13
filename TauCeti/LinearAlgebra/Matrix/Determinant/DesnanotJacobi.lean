/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import TauCeti.Algebra.BigOperators.Ring.Finset
import TauCeti.Algebra.Ring.Parity
import TauCeti.Data.Finset.Sort
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic
import TauCeti.LinearAlgebra.Matrix.Adjugate.UpdateCol
import TauCeti.LinearAlgebra.Matrix.Determinant.Jacobi

/-!
# Desnanot–Jacobi identity

The Desnanot–Jacobi identity (also known as Lewis Carroll's identity) expresses the product of the
determinant of an `(n + 2) × (n + 2)` matrix `A` and the minor obtained by deleting two rows
`i < i'` and two columns `j < j'` in terms of the four `(n + 1) × (n + 1)` minors formed by
deleting one row from `{i, i'}` and one column from `{j, j'}`:

`det A * det (A[Iᶜ, Jᶜ]) = det (A[iᶜ, jᶜ]) * det (A[i'ᶜ, j'ᶜ])`
`- det (A[iᶜ, j'ᶜ]) * det (A[i'ᶜ, jᶜ])`.

It holds over an arbitrary commutative ring `R`, relating minors of three consecutive orders `n`,
`n + 1`, and `n + 2`. In `TauCeti.LinearAlgebra.Matrix.Determinant.TotallyNonneg.Cryer`, it yields
Cryer's leading-minor lemma (`Matrix.leadingMinor_pos_of_isTotallyNonneg`) by connecting a
vanishing leading `(n + 1) × (n + 1)` principal minor to neighboring minors of order `n + 1` and
`n`.

Appending a standard basis column to a `(k + 3) × (k + 2)` matrix turns the identity into
Sylvester's three-term identity among its maximal minors and the minors of one order less on its
first `k + 1` columns. In `TauCeti.LinearAlgebra.Matrix.Determinant.TotallyNonneg.Fekete` it
reduces the positivity of all minors to that of the minors on consecutive rows and columns.

## Main results

* `Matrix.det_mul_det_submatrix_eq_sub`: the Desnanot–Jacobi identity over any commutative ring.
* `Matrix.det_submatrix_succAbove_mul_det_submatrix_eq_add`: Sylvester's three-term identity for
  the maximal minors of a `(k + 3) × (k + 2)` matrix, with the first and the last row among the
  three deleted ones.

## References

* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  Section 0.8.4.
* D. M. Bressoud, *Proofs and Confirmations: The Story of the Alternating Sign Matrix Conjecture*,
  Cambridge University Press, 1999, Chapter 3.
-/

public section

open Finset

namespace Matrix

/-- The Desnanot–Jacobi identity multiplied by `A.det`. -/
private theorem det_mul_desnanot_jacobi {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin (n + 2)) (Fin (n + 2)) R) {i i' j j' : Fin (n + 2)}
    (hi : i < i') (hj : j < j') :
    A.det * (A.det * (A.submatrix (i'.succAbove ∘ (i.castPred (Fin.ne_last_of_lt hi)).succAbove)
        (j'.succAbove ∘ (j.castPred (Fin.ne_last_of_lt hj)).succAbove)).det) =
      A.det * ((A.submatrix i.succAbove j.succAbove).det *
          (A.submatrix i'.succAbove j'.succAbove).det -
        (A.submatrix i.succAbove j'.succAbove).det *
          (A.submatrix i'.succAbove j.succAbove).det) := by
  have hIc : #({i, i'} : Finset (Fin (n + 2)))ᶜ = n := by
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_pair hi.ne]; omega
  have hJc : #({j, j'} : Finset (Fin (n + 2)))ᶜ = n := by
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_pair hj.ne]; omega
  have hjac := det_mul_det_submatrix_adjugate A hIc hJc
  simp only [compl_compl] at hjac
  let e : Fin 2 ≃o Fin (n + 2 - n) := Fin.castOrderIso (by omega)
  have hJ_card : #({j, j'} : Finset (Fin (n + 2))) = n + 2 - n := by
    rw [Finset.card_pair hj.ne]; omega
  have hI_card : #({i, i'} : Finset (Fin (n + 2))) = n + 2 - n := by
    rw [Finset.card_pair hi.ne]; omega
  have hL : ((adjugate A).submatrix
      (({j, j'} : Finset (Fin (n + 2))).orderEmbOfFin hJ_card)
      (({i, i'} : Finset (Fin (n + 2))).orderEmbOfFin hI_card)).det =
      (-1 : R) ^ ((i : ℕ) + i' + j + j') *
        ((A.submatrix i.succAbove j.succAbove).det *
            (A.submatrix i'.succAbove j'.succAbove).det -
          (A.submatrix i.succAbove j'.succAbove).det *
            (A.submatrix i'.succAbove j.succAbove).det) := by
    rw [← det_submatrix_equiv_self e.toEquiv, submatrix_submatrix, OrderIso.coe_toEquiv]
    rw [Finset.orderEmbOfFin_pair_comp_castOrderIso hj,
      Finset.orderEmbOfFin_pair_comp_castOrderIso hi, det_submatrix_adjugate_vecCons]
  have hsign : (-1 : R) ^ (∑ x ∈ ({i, i'} : Finset (Fin (n + 2)))ᶜ, (x : ℕ) +
      ∑ y ∈ ({j, j'} : Finset (Fin (n + 2)))ᶜ, (y : ℕ)) =
      (-1 : R) ^ ((i : ℕ) + i' + j + j') := by
    simpa only [Finset.sum_pair hi.ne, Finset.sum_pair hj.ne, add_assoc] using
      Finset.neg_one_pow_sum_compl_add_sum_compl {i, i'} {j, j'} (fun x : Fin (n + 2) => (x : ℕ))
  rw [hL, hsign, Finset.orderEmbOfFin_compl_pair hi hIc,
    Finset.orderEmbOfFin_compl_pair hj hJc] at hjac
  set ε : R := (-1 : R) ^ ((i : ℕ) + i' + j + j')
  set D := (A.submatrix (i'.succAbove ∘ (i.castPred (Fin.ne_last_of_lt hi)).succAbove)
      (j'.succAbove ∘ (j.castPred (Fin.ne_last_of_lt hj)).succAbove)).det
  set M := (A.submatrix i.succAbove j.succAbove).det *
      (A.submatrix i'.succAbove j'.succAbove).det -
    (A.submatrix i.succAbove j'.succAbove).det * (A.submatrix i'.succAbove j.succAbove).det
  have hε : ε * ε = 1 := TauCeti.neg_one_pow_mul_neg_one_pow _
  have hpow : A.det ^ (n + 2 - n) = A.det ^ 2 := by congr 1; omega
  rw [hpow] at hjac
  calc
    A.det * (A.det * D) = (ε * ε) * (A.det ^ 2 * D) := by rw [hε, one_mul]; ring
    _ = ε * (ε * A.det ^ 2 * D) := by ring
    _ = ε * (A.det * (ε * M)) := by rw [hjac]
    _ = (ε * ε) * (A.det * M) := by ring
    _ = A.det * M := by rw [hε, one_mul]

/-- **Desnanot–Jacobi identity** (Lewis Carroll's identity): for an `(n + 2) × (n + 2)` matrix `A`
over a commutative ring and indices `i < i'`, `j < j'`, the product of `det A` and the minor
deleting rows `i, i'` and columns `j, j'` equals the `2 × 2` determinant of the complementary
`(n + 1) × (n + 1)` minors. -/
theorem det_mul_det_submatrix_eq_sub {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin (n + 2)) (Fin (n + 2)) R) {i i' j j' : Fin (n + 2)}
    (hi : i < i') (hj : j < j') :
    A.det * (A.submatrix (i'.succAbove ∘ (i.castPred (Fin.ne_last_of_lt hi)).succAbove)
        (j'.succAbove ∘ (j.castPred (Fin.ne_last_of_lt hj)).succAbove)).det =
      (A.submatrix i.succAbove j.succAbove).det * (A.submatrix i'.succAbove j'.succAbove).det -
        (A.submatrix i.succAbove j'.succAbove).det *
          (A.submatrix i'.succAbove j.succAbove).det := by
  let A' := mvPolynomialX (Fin (n + 2)) (Fin (n + 2)) ℤ
  suffices h :
      A'.det * (A'.submatrix (i'.succAbove ∘ (i.castPred (Fin.ne_last_of_lt hi)).succAbove)
          (j'.succAbove ∘ (j.castPred (Fin.ne_last_of_lt hj)).succAbove)).det =
        (A'.submatrix i.succAbove j.succAbove).det *
            (A'.submatrix i'.succAbove j'.succAbove).det -
          (A'.submatrix i.succAbove j'.succAbove).det *
            (A'.submatrix i'.succAbove j.succAbove).det by
    let f : MvPolynomial (Fin (n + 2) × Fin (n + 2)) ℤ →+* R :=
      MvPolynomial.eval₂Hom (Int.castRingHom R) (fun p => A p.1 p.2)
    have hf : A'.map f = A := mvPolynomialX_map_eval₂ (Int.castRingHom R) A
    have hmap := congrArg f h
    simp only [map_mul, map_sub, RingHom.map_det_submatrix] at hmap
    rwa [RingHom.map_det, RingHom.mapMatrix_apply, hf] at hmap
  exact mul_left_cancel₀ (det_mvPolynomialX_ne_zero (Fin (n + 2)) ℤ)
    (det_mul_desnanot_jacobi A' hi hj)

/-- The determinant of a matrix whose last column is the standard basis vector at `r` is its
cofactor at `(r, last)`. -/
private theorem det_eq_neg_one_pow_mul_of_col_last_eq_single {R : Type*} [CommRing R] {n : ℕ}
    (C : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (r : Fin (n + 1))
    (h : ∀ i, C i (Fin.last n) = if i = r then 1 else 0) :
    C.det = (-1) ^ ((r : ℕ) + n) * (C.submatrix r.succAbove Fin.castSucc).det := by
  have hC : C.updateCol (Fin.last n) (Pi.single r 1) = C := by
    ext i j
    rcases eq_or_ne j (Fin.last n) with rfl | hj
    · simp [h, Pi.single_apply]
    · simp [updateCol_ne hj]
  conv_lhs => rw [← hC]
  rw [det_updateCol_single_one, adjugate_fin_succ_eq_det_submatrix, Fin.succAbove_last,
    Fin.val_last]

/-- **Sylvester's three-term identity** for the maximal minors of a `(k + 3) × (k + 2)` matrix `N`.
Let `b = q.castSucc.succ` be a row strictly between the first and the last one. Write `N_X` for
the minor of `N` without the rows `X`, and `N'_X` for the minor without the rows `X` and the last
column. Then `N_b * N'_{0, last} = N_0 * N'_{b, last} + N_last * N'_{0, b}`.

It is the Desnanot–Jacobi identity for `N` with the standard basis column at `b` appended, for
the rows `0, last` and the last two columns. -/
theorem det_submatrix_succAbove_mul_det_submatrix_eq_add {R : Type*} [CommRing R] {k : ℕ}
    (N : Matrix (Fin (k + 3)) (Fin (k + 2)) R) (q : Fin (k + 1)) :
    (N.submatrix q.castSucc.succ.succAbove id).det *
        (N.submatrix (Fin.succ ∘ Fin.castSucc) Fin.castSucc).det =
      (N.submatrix Fin.succ id).det *
          (N.submatrix (Fin.castSucc ∘ q.succ.succAbove) Fin.castSucc).det +
        (N.submatrix Fin.castSucc id).det *
          (N.submatrix (Fin.succ ∘ q.castSucc.succAbove) Fin.castSucc).det := by
  let M : Matrix (Fin (k + 3)) (Fin (k + 3)) R :=
    of fun i => Fin.snoc (α := fun _ => R) (N i) (if i = q.castSucc.succ then 1 else 0)
  have hM (i : Fin (k + 3)) (j : Fin (k + 2)) : M i j.castSucc = N i j := by simp [M]
  have hMl (i : Fin (k + 3)) : M i (Fin.last _) = if i = q.castSucc.succ then 1 else 0 := by
    simp [M]
  have hDJ := det_mul_det_submatrix_eq_sub M
    (show (0 : Fin (k + 3)) < Fin.last (k + 2) from Fin.last_pos (n := k + 1))
    (Fin.castSucc_lt_last (Fin.last (k + 1)))
  have h₁ : M.det = (-1) ^ ((q : ℕ) + 1 + (k + 2)) *
      (N.submatrix q.castSucc.succ.succAbove id).det := by
    rw [det_eq_neg_one_pow_mul_of_col_last_eq_single M q.castSucc.succ hMl]
    congr 2
    ext i j
    simp [hM]
  have h₂ : (M.submatrix ((Fin.last (k + 2)).succAbove ∘ (Fin.castPred 0 (by simp)).succAbove)
      ((Fin.last (k + 2)).succAbove ∘
        ((Fin.last (k + 1)).castSucc.castPred (by simp)).succAbove)).det =
      (N.submatrix (Fin.succ ∘ Fin.castSucc) Fin.castSucc).det := by
    congr 1
    ext i j
    simp [hM]
  have h₃ : (M.submatrix (Fin.succAbove 0) (Fin.last (k + 1)).castSucc.succAbove).det =
      (-1) ^ ((q : ℕ) + (k + 1)) *
        (N.submatrix (Fin.succ ∘ q.castSucc.succAbove) Fin.castSucc).det := by
    rw [det_eq_neg_one_pow_mul_of_col_last_eq_single _ q.castSucc (fun i => by simp [hMl])]
    congr 2
    ext i j
    simp [hM, Fin.succAbove_castSucc_of_lt]
  have h₄ : (M.submatrix (Fin.last (k + 2)).succAbove (Fin.last (k + 2)).succAbove).det =
      (N.submatrix Fin.castSucc id).det := by
    congr 1
    ext i j
    simp [hM]
  have h₅ : (M.submatrix (Fin.succAbove 0) (Fin.last (k + 2)).succAbove).det =
      (N.submatrix Fin.succ id).det := by
    congr 1
    ext i j
    simp [hM]
  have h₆ : (M.submatrix (Fin.last (k + 2)).succAbove (Fin.last (k + 1)).castSucc.succAbove).det =
      (-1) ^ ((q : ℕ) + 1 + (k + 1)) *
        (N.submatrix (Fin.castSucc ∘ q.succ.succAbove) Fin.castSucc).det := by
    rw [det_eq_neg_one_pow_mul_of_col_last_eq_single _ q.succ
      (fun i => by simp [hMl, ← Fin.castSucc_succ])]
    congr 2
    ext i j
    simp [hM, Fin.succAbove_castSucc_of_lt]
  rw [h₁, h₂, h₃, h₄, h₅, h₆] at hDJ
  -- The three signs are `± (-1) ^ (q + k)`, a unit.
  refine (((isUnit_neg_one (α := R)).pow ((q : ℕ) + k)).neg).mul_left_cancel ?_
  linear_combination hDJ

end Matrix
