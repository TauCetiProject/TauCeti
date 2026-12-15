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

end Matrix
