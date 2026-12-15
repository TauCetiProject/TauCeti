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
import TauCeti.LinearAlgebra.Matrix.Determinant.Basic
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

## Main results

* `Matrix.det_mul_det_submatrix_eq_sub`: the Desnanot–Jacobi identity over any commutative ring.
* `Matrix.det_submatrix_succAbove_mul_det_eq_add`: a three-term identity for an
  `(m + 2) × (m + 1)` matrix `N` and rows `a < b < c`, namely
  `N_b N'_{ac} = N_a N'_{bc} + N_c N'_{ab}`, where `N_x` deletes the row `x` and `N'_{xy}` deletes
  the rows `x, y` and the last column. It is the Desnanot–Jacobi identity for `N` with the unit
  column at row `b` appended.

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

variable {R : Type*} [CommRing R]

/-- The square matrix obtained from an `(m + 2) × (m + 1)` matrix `N` by appending the unit column
at row `b`. -/
private def appendUnitColumn {m : ℕ} (N : Matrix (Fin (m + 2)) (Fin (m + 1)) R) (b : Fin (m + 2)) :
    Matrix (Fin (m + 2)) (Fin (m + 2)) R :=
  of fun i j ↦ Fin.lastCases (if i = b then 1 else 0) (fun j ↦ N i j) j

private theorem appendUnitColumn_submatrix_castSucc {m : ℕ}
    (N : Matrix (Fin (m + 2)) (Fin (m + 1)) R) (b x : Fin (m + 2)) :
    (appendUnitColumn N b).submatrix x.succAbove Fin.castSucc = N.submatrix x.succAbove id := by
  ext i j
  simp [appendUnitColumn]

/-- Deleting the row `x ≠ b` and the column `m` from `N` with the unit column at `b` appended,
and expanding along the unit column. -/
private theorem det_appendUnitColumn_submatrix {m : ℕ} (N : Matrix (Fin (m + 2)) (Fin (m + 1)) R)
    {b x : Fin (m + 2)} {r : Fin (m + 1)} (hr : x.succAbove r = b) :
    ((appendUnitColumn N b).submatrix x.succAbove (Fin.last m).castSucc.succAbove).det =
      (-1) ^ ((r : ℕ) + m) * (N.submatrix (x.succAbove ∘ r.succAbove) Fin.castSucc).det := by
  rw [det_eq_mul_det_submatrix_succAbove_of_col (r := r) (c := Fin.last m) _ fun i hi ↦ ?_]
  · have hrb : ((appendUnitColumn N b).submatrix x.succAbove (Fin.last m).castSucc.succAbove) r
        (Fin.last m) = 1 := by simp [appendUnitColumn, hr]
    rw [hrb, mul_one, Fin.val_last]
    congr 2
    ext i j
    simp [appendUnitColumn]
  · have : x.succAbove i ≠ b := fun h ↦ hi (Fin.succAbove_right_injective (h.trans hr.symm))
    simp [appendUnitColumn, this]

/-- **A three-term identity** for an `(m + 2) × (m + 1)` matrix `N` and rows `a < b < c`: with
`N_x` the minor without the row `x` and `N'_{xy}` the minor without the rows `x, y` and the last
column, `N_b N'_{ac} = N_a N'_{bc} + N_c N'_{ab}`. -/
theorem det_submatrix_succAbove_mul_det_eq_add {m : ℕ}
    (N : Matrix (Fin (m + 2)) (Fin (m + 1)) R) {a b c : Fin (m + 2)} (hab : a < b) (hbc : b < c) :
    (N.submatrix b.succAbove id).det *
        (N.submatrix (c.succAbove ∘ (a.castPred (Fin.ne_last_of_lt (hab.trans hbc))).succAbove)
          Fin.castSucc).det =
      (N.submatrix a.succAbove id).det *
          (N.submatrix (c.succAbove ∘ (b.castPred (Fin.ne_last_of_lt hbc)).succAbove)
            Fin.castSucc).det +
        (N.submatrix c.succAbove id).det *
          (N.submatrix (a.succAbove ∘ (b.pred (Fin.ne_zero_of_lt hab)).succAbove)
            Fin.castSucc).det := by
  -- append to `N` the unit column at row `b`
  set B := appendUnitColumn N b
  have hdj := det_mul_det_submatrix_eq_sub B (hab.trans hbc)
    (Fin.castSucc_lt_last (Fin.last m))
  have hb0 : (b : ℕ) ≠ 0 := by have : (a : ℕ) < b := hab; omega
  -- the minors of `B` in terms of those of `N`
  have h1 : B.det = (-1) ^ ((b : ℕ) + (m + 1)) * (N.submatrix b.succAbove id).det := by
    rw [det_eq_mul_det_submatrix_succAbove_of_col B (r := b) (c := Fin.last (m + 1))
      fun i hi ↦ by simp [B, appendUnitColumn, hi], Fin.succAbove_last,
      appendUnitColumn_submatrix_castSucc, Fin.val_last]
    simp [B, appendUnitColumn]
  have h2 : B.submatrix (c.succAbove ∘ (a.castPred (Fin.ne_last_of_lt (hab.trans hbc))).succAbove)
      ((Fin.last (m + 1)).succAbove ∘ ((Fin.last m).castSucc.castPred
        (Fin.ne_last_of_lt (Fin.castSucc_lt_last (Fin.last m)))).succAbove) =
      N.submatrix (c.succAbove ∘ (a.castPred (Fin.ne_last_of_lt (hab.trans hbc))).succAbove)
        Fin.castSucc := by
    ext i j
    simp [B, appendUnitColumn]
  have h3 (x : Fin (m + 2)) : B.submatrix x.succAbove (Fin.last (m + 1)).succAbove =
      N.submatrix x.succAbove id := by
    rw [Fin.succAbove_last, appendUnitColumn_submatrix_castSucc]
  have h4 := det_appendUnitColumn_submatrix N (Fin.succAbove_pred_of_lt a b hab)
  have h5 := det_appendUnitColumn_submatrix N (Fin.succAbove_castPred_of_lt c b hbc)
  rw [h1, h2, h3, h3, h4, h5] at hdj
  have hp : ((b.pred (Fin.ne_zero_of_lt hab) : Fin (m + 1)) : ℕ) + m + 2 = (b : ℕ) + (m + 1) := by
    simp only [Fin.val_pred]
    omega
  have hc : ((b.castPred (Fin.ne_last_of_lt hbc) : Fin (m + 1)) : ℕ) + m =
      ((b.pred (Fin.ne_zero_of_lt hab) : Fin (m + 1)) : ℕ) + m + 1 := by
    simp only [Fin.val_pred, Fin.coe_castPred]
    omega
  rw [← hp, pow_add, hc] at hdj
  rcases neg_one_pow_eq_or R ((b.pred (Fin.ne_zero_of_lt hab) : ℕ) + m) with he | he <;>
    simp only [pow_succ, pow_zero, he] at hdj <;>
    first | linear_combination hdj | linear_combination (-1 : R) * hdj

end Matrix
