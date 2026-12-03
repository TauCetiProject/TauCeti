/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Design.Basic

import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.Matrix.Determinant.RankOne

/-!
# The determinant of a symmetric design

The incidence matrix `N` of a symmetric `2`-`(v, k, ℓ)` design is square once the blocks are
indexed by the points through a bijection `e : P ≃ L`. Its Gram matrix is
`N Nᵀ = (k - ℓ) I + ℓ J`, whose determinant is `(k - ℓ + v ℓ) (k - ℓ) ^ (v - 1)` by the matrix
determinant lemma, and `k - ℓ + v ℓ = k²` by the parameter relation `k (k - 1) = ℓ (v - 1)`.
Hence `(det N)² = k² (k - ℓ) ^ (v - 1)` over every commutative ring
(`TauCeti.Design.IsSymmetricDesign.det_sq`).

Over `ℤ` this is a strong restriction on the parameters. If `v` is even then `v - 1` is odd, so
`k - ℓ` is a rational square times `(det N)²`, hence a square: this is the even case of the
Bruck–Ryser–Chowla theorem (`TauCeti.Design.IsSymmetricDesign.isSquare_of_even`). For instance
no symmetric `2`-`(22, 7, 2)` design exists, although `7 · 6 = 2 · 21`.

## Main results

* `TauCeti.Design.IsSymmetricDesign.add_mul_sub_one_eq_sq`: `k + ℓ (v - 1) = k²`.
* `TauCeti.Design.IsSymmetricDesign.det_sq`: `(det N)² = k² (k - ℓ) ^ (v - 1)`.
* `TauCeti.Design.IsSymmetricDesign.isSquare_of_even`: if `v` is even, `k - ℓ` is a square.

## References

* A. E. Brouwer and H. Van Maldeghem, *Strongly Regular Graphs*, Encyclopedia of Mathematics and
  its Applications 182, Cambridge University Press, 2022, §8.3.1 and Theorem 8.3.1, p. 201.
-/

public section

open Matrix

namespace TauCeti.Design

variable {P L : Type*} {inc : P → L → Prop} {v k ℓ : ℕ}

/-- The parameter relation `k (k - 1) = ℓ (v - 1)` of a symmetric `2`-`(v, k, ℓ)` design, in the
form `k + ℓ (v - 1) = k²`. -/
theorem IsSymmetricDesign.add_mul_sub_one_eq_sq (h : IsSymmetricDesign inc v k ℓ) :
    k + ℓ * (v - 1) = k ^ 2 := by
  rw [← h.toIsTwoDesign.replication_mul_sub_one, h.toIsTwoDesign.isSymmetricDesign_iff.1 h]
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by have := h.two_le; omega⟩
  rw [add_tsub_cancel_right]
  ring

/-- **The determinant of a symmetric design.** For a symmetric `2`-`(v, k, ℓ)` design and any
bijection `e` from the points to the blocks, the square incidence matrix `N` with columns ordered
by `e` satisfies `(det N)² = k² (k - ℓ) ^ (v - 1)` over every commutative ring. -/
theorem IsSymmetricDesign.det_sq [Fintype P] [DecidableEq P] [DecidableRel inc]
    {R : Type*} [CommRing R] (h : IsSymmetricDesign inc v k ℓ) (e : P ≃ L) :
    ((incMatrix R inc).submatrix id e).det ^ 2 = (k : R) ^ 2 * ((k : R) - ℓ) ^ (v - 1) := by
  let := Fintype.ofEquiv P e
  have hr : replication v k ℓ = k := h.toIsTwoDesign.isSymmetricDesign_iff.1 h
  have hcard : Fintype.card P = v := by
    rw [← Nat.card_eq_fintype_card, h.card_points]
  set N := incMatrix R inc
  have hgram : N.submatrix id e * (N.submatrix id e)ᵀ =
      ((k : R) - ℓ) • (1 : Matrix P P R) + vecMulVec (fun _ ↦ (ℓ : R)) fun _ ↦ 1 := by
    rw [transpose_submatrix, submatrix_mul_equiv N Nᵀ id e id, submatrix_id_id]
    have hJ : (ℓ : R) • (Matrix.of fun _ _ ↦ 1 : Matrix P P R) =
        vecMulVec (fun _ ↦ (ℓ : R)) fun _ ↦ 1 := by
      ext; simp [vecMulVec_apply]
    rw [h.toIsTwoDesign.incMatrix_mul_transpose, hr, hJ]
  rw [sq]
  nth_rewrite 2 [← det_transpose]
  rw [← det_mul, hgram, det_smul_one_add_vecMulVec, hcard]
  obtain ⟨w, rfl⟩ : ∃ w, v = w + 1 := ⟨v - 1, by have := h.lt_card; omega⟩
  have hsq : ((k + ℓ * w : ℕ) : R) = ((k ^ 2 : ℕ) : R) := by
    rw [← add_tsub_cancel_right w 1, h.add_mul_sub_one_eq_sq]
  push_cast at hsq
  simp only [dotProduct, mul_one, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul,
    add_tsub_cancel_right, Nat.cast_add, Nat.cast_one]
  linear_combination ((k : R) - ℓ) ^ w * hsq

/-- **The Bruck–Ryser–Chowla theorem, even case.** If a symmetric `2`-`(v, k, ℓ)` design exists
and `v` is even, then `k - ℓ` is a perfect square. -/
theorem IsSymmetricDesign.isSquare_of_even (h : IsSymmetricDesign inc v k ℓ) (hv : Even v) :
    IsSquare (k - ℓ) := by
  have := h.finite_points
  have := h.finite_blocks
  let := Fintype.ofFinite P
  let := Fintype.ofFinite L
  classical
  have hcard : Fintype.card P = Fintype.card L := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, h.card_points, h.card_blocks_eq]
  have hℓk : ℓ < k := by
    simpa only [h.toIsTwoDesign.isSymmetricDesign_iff.1 h] using h.toIsTwoDesign.lt_replication
  -- `v - 1 = 2 j + 1`, so `(det N)² = (k (k - ℓ) ^ j)² (k - ℓ)`.
  obtain ⟨j, hj⟩ : ∃ j, v - 1 = 2 * j + 1 := by
    obtain ⟨i, hi⟩ := hv
    exact ⟨i - 1, by have := h.lt_card; omega⟩
  set m : ℕ := k - ℓ with hm
  have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hdet := h.det_sq (R := ℚ) (Fintype.equivOfCardEq hcard)
  set D := ((incMatrix ℚ inc).submatrix id (Fintype.equivOfCardEq hcard)).det
  have hmcast : (k : ℚ) - ℓ = m := by rw [hm, Nat.cast_sub hℓk.le]
  rw [hmcast, hj] at hdet
  rw [← Rat.isSquare_natCast_iff]
  refine ⟨D / (k * (m : ℚ) ^ j), ?_⟩
  field_simp
  linear_combination -hdet

end TauCeti.Design
