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

Stated for the rows `i` and `i.succAbove r` in either order, the identity is the inductive step of
the alternation of the partial Laplace sums of a totally nonnegative matrix, in
`TauCeti.LinearAlgebra.Matrix.Determinant.TotallyNonneg.PartialLaplace`.

Applied to a block of consecutive rows and columns, the identity relates the solid minors of a
rectangular matrix. In `TauCeti.LinearAlgebra.Matrix.Determinant.TotallyNonneg.InitialMinors` it
deduces the positivity of all solid minors from that of the initial ones.

## Main results

* `Matrix.det_mul_det_submatrix_eq_sub`: the Desnanot–Jacobi identity over any commutative ring.
* `Matrix.det_submatrix_castLE_natAdd_mul_det_eq_sub`: the same identity for the solid minors of a
  rectangular matrix, those on consecutive rows and consecutive columns.
* `Matrix.det_mul_det_submatrix_succAbove_comp_eq`: the same identity with the deleted rows given
  as `i` and `i.succAbove r`, in either order.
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
    simpa only [Finset.compl_eq_univ_sdiff, Finset.sum_pair hi.ne, Finset.sum_pair hj.ne,
      add_assoc] using
      Finset.neg_one_pow_sum_sdiff_add_sum_sdiff (Finset.subset_univ {i, i'})
        (Finset.subset_univ {j, j'}) (fun x : Fin (n + 2) => (x : ℕ))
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

/-- The Desnanot–Jacobi identity for *solid* minors, those on consecutive rows and consecutive
columns. Write `D k a b` for the minor of `A` of order `k` whose first row is `a` and whose first
column is `b`. Then `D (m + 2) i j * D m (i + 1) (j + 1)` is equal to
`D (m + 1) (i + 1) (j + 1) * D (m + 1) i j - D (m + 1) (i + 1) j * D (m + 1) i (j + 1)`. -/
theorem det_submatrix_castLE_natAdd_mul_det_eq_sub {R : Type*} [CommRing R] {p q : ℕ}
    (A : Matrix (Fin p) (Fin q) R) {i j m : ℕ} (hi : i + (m + 2) ≤ p) (hj : j + (m + 2) ≤ q) :
    (A.submatrix (fun r ↦ Fin.castLE hi (Fin.natAdd i r))
        (fun r ↦ Fin.castLE hj (Fin.natAdd j r))).det *
      (A.submatrix (fun r : Fin m ↦ Fin.castLE (by omega) (Fin.natAdd (i + 1) r))
        (fun r : Fin m ↦ Fin.castLE (by omega) (Fin.natAdd (j + 1) r))).det =
    (A.submatrix (fun r : Fin (m + 1) ↦ Fin.castLE (by omega) (Fin.natAdd (i + 1) r))
        (fun r : Fin (m + 1) ↦ Fin.castLE (by omega) (Fin.natAdd (j + 1) r))).det *
      (A.submatrix (fun r : Fin (m + 1) ↦ Fin.castLE (by omega) (Fin.natAdd i r))
        (fun r : Fin (m + 1) ↦ Fin.castLE (by omega) (Fin.natAdd j r))).det -
    (A.submatrix (fun r : Fin (m + 1) ↦ Fin.castLE (by omega) (Fin.natAdd (i + 1) r))
        (fun r : Fin (m + 1) ↦ Fin.castLE (by omega) (Fin.natAdd j r))).det *
      (A.submatrix (fun r : Fin (m + 1) ↦ Fin.castLE (by omega) (Fin.natAdd i r))
        (fun r : Fin (m + 1) ↦ Fin.castLE (by omega) (Fin.natAdd (j + 1) r))).det := by
  have h := det_mul_det_submatrix_eq_sub (A.submatrix (fun r ↦ Fin.castLE hi (Fin.natAdd i r))
    (fun r ↦ Fin.castLE hj (Fin.natAdd j r))) (Fin.last_pos (n := m)) (Fin.last_pos (n := m))
  simp only [submatrix_submatrix] at h
  convert h using 5 <;>
  · ext
    simp [Fin.succAbove_last, add_comm, add_left_comm]

/-- The Desnanot–Jacobi identity with the two deleted rows given as `i` and `i.succAbove r`, in
either order. The minor of `A` without these rows is `A.submatrix (i.succAbove ∘ r.succAbove)`, and
the sign is `-1` when the row `i.succAbove r` precedes `i`. -/
theorem det_mul_det_submatrix_succAbove_comp_eq {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin (n + 2)) (Fin (n + 2)) R) (i : Fin (n + 2)) (r : Fin (n + 1))
    {j j' : Fin (n + 2)} (hj : j < j') :
    A.det * (A.submatrix (i.succAbove ∘ r.succAbove)
        (j'.succAbove ∘ (j.castPred (Fin.ne_last_of_lt hj)).succAbove)).det =
      (if r.castSucc < i then -1 else 1) *
        ((A.submatrix i.succAbove j.succAbove).det *
            (A.submatrix (i.succAbove r).succAbove j'.succAbove).det -
          (A.submatrix i.succAbove j'.succAbove).det *
            (A.submatrix (i.succAbove r).succAbove j.succAbove).det) := by
  split_ifs with h
  · have hDJ := det_mul_det_submatrix_eq_sub A h hj
    rw [Fin.castPred_castSucc] at hDJ
    rw [Fin.succAbove_of_castSucc_lt _ _ h, hDJ]
    ring
  · have h' : i ≤ r.castSucc := not_lt.mp h
    have hlt : i < i.succAbove r := (Fin.lt_succAbove_iff_le_castSucc i r).2 h'
    have hrows : (i.succAbove r).succAbove ∘ (i.castPred (Fin.ne_last_of_lt hlt)).succAbove =
        i.succAbove ∘ r.succAbove := by
      funext k
      rw [Function.comp_apply, ← Fin.predAbove_of_le_castSucc r i h']
      exact Fin.succAbove_succAbove_succAbove_predAbove i r k
    rw [← hrows, det_mul_det_submatrix_eq_sub A hlt hj]
    ring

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
  have hDJ := det_mul_det_submatrix_eq_sub M
    (show (0 : Fin (k + 3)) < Fin.last (k + 2) from Fin.last_pos (n := k + 1))
    (Fin.castSucc_lt_last (Fin.last (k + 1)))
  have h₁ : M.det = (-1) ^ ((q : ℕ) + 1 + (k + 2)) *
      (N.submatrix q.castSucc.succ.succAbove id).det := by
    rw [det_eq_neg_one_pow_mul_det_submatrix_of_col_eq_single M q.castSucc.succ (Fin.last _)
      (funext fun i => by simp [M, Pi.single_apply])]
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
    rw [det_eq_neg_one_pow_mul_det_submatrix_of_col_eq_single _ q.castSucc (Fin.last _)
      (funext fun i => by simp [M, Pi.single_apply])]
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
    rw [det_eq_neg_one_pow_mul_det_submatrix_of_col_eq_single _ q.succ (Fin.last _)
      (funext fun i => by simp [M, Pi.single_apply, ← Fin.castSucc_succ])]
    congr 2
    ext i j
    simp [hM, Fin.succAbove_castSucc_of_lt]
  rw [h₁, h₂, h₃, h₄, h₅, h₆] at hDJ
  -- The three signs are `± (-1) ^ (q + k)`, a unit.
  refine (((isUnit_neg_one (α := R)).pow ((q : ℕ) + k)).neg).mul_left_cancel ?_
  linear_combination hDJ

end Matrix
