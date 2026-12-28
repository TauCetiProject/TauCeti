/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Fin.Sum
public import TauCeti.LinearAlgebra.Matrix.Pfaffian.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.LinearAlgebra.ExteriorAlgebra.IotaMulti
import TauCeti.LinearAlgebra.Matrix.Determinant.Reindex
import TauCeti.LinearAlgebra.Matrix.Alternating.Congruence
import TauCeti.LinearAlgebra.Matrix.Pfaffian.DividedPower

/-!
# The Pfaffian as a sum over permutations

For a square matrix `A` indexed by `Fin (2 * N)` with `Aᵀ = -A`, the signed sum

`∑ σ, sign σ * ∏ j, A (σ (2 j)) (σ (2 j + 1))`

over all permutations of the indices is `2 ^ N * N! * pfaffian A`: each perfect matching is counted
once for each order of its `N` arcs and each orientation of every arc. Over a field of
characteristic zero this is the usual formula for the Pfaffian as a normalized sum over
permutations. For an arbitrary matrix `C` the same sum is `N! * pfaffian (C - Cᵀ)`, with no factor
`2 ^ N`. Both hold over every commutative ring.

The sum makes sense for a family of matrices `C j`, one for each pair of positions
`(2 j, 2 j + 1)`, and antisymmetrizing all of them multiplies it by `2 ^ N`. The positions are
written with `TauCeti.finSumFinInterleaveEquiv N`, which sends `inl j` to `2 * j` and `inr j` to
`2 * j + 1`.

All three are read off from a product in the exterior algebra: the product of the two-forms
`∑ i k, C j i k • e i ∧ e k`, `j = 0, …, N - 1`, is the signed sum times the volume element
(`ExteriorAlgebra.prod_ofFn_sum_smul_ι_mul_ι`).

## Main results

* `Matrix.sum_sign_mul_prod_sub_transpose`: antisymmetrizing all `N` matrices multiplies the signed
  sum by `2 ^ N`.
* `Matrix.sum_sign_mul_prod_eq_factorial_mul_pfaffian_sub_transpose`: for an arbitrary matrix `C`
  the signed sum is `N! * pfaffian (C - Cᵀ)`.
* `Matrix.sum_sign_mul_prod_eq_two_pow_mul_factorial_mul_pfaffian`: when `Aᵀ = -A` the signed sum is
  `2 ^ N * N! * pfaffian A`.
* `Matrix.two_pow_mul_det_fromCols_submatrix_finSumFinInterleaveEquiv`: the determinant with
  interleaved columns `U₀, V₀, U₁, V₁, …` as a signed sum of this kind in the `2 × 2` minors of the
  pairs of columns; `Matrix.det_fromCols_submatrix_finSumFinInterleaveEquiv` gives it in the entries
  of the columns.

## References

* H. E. Haber, *Notes on antisymmetric matrices and the pfaffian*: the Pfaffian as a sum over
  permutations.
-/

public section

open Equiv Finset TauCeti
open scoped Nat

namespace Matrix

variable {N : ℕ} {R : Type*} [CommRing R]

/-- **Antisymmetrizing the factors.** Over every commutative ring, replacing each of the matrices
`C 0, …, C (N - 1)` by `C j - (C j)ᵀ` multiplies the signed sum over permutations
`∑ σ, sign σ * ∏ j, C j (σ (2 j)) (σ (2 j + 1))` by `2 ^ N`. -/
theorem sum_sign_mul_prod_sub_transpose (C : Fin N → Matrix (Fin (2 * N)) (Fin (2 * N)) R) :
    ∑ σ : Perm (Fin (2 * N)), ((σ.sign : ℤ) : R) *
        ∏ j, (C j - (C j)ᵀ) (σ (finSumFinInterleaveEquiv N (.inl j)))
          (σ (finSumFinInterleaveEquiv N (.inr j))) =
      2 ^ N * ∑ σ : Perm (Fin (2 * N)), ((σ.sign : ℤ) : R) *
        ∏ j, C j (σ (finSumFinInterleaveEquiv N (.inl j)))
          (σ (finSumFinInterleaveEquiv N (.inr j))) := by
  apply (Pi.basisFun R (Fin (2 * N))).smul_ιMulti_injective
  simp only [mul_smul]
  rw [← ExteriorAlgebra.prod_ofFn_sum_smul_ι_mul_ι fun j ↦ C j - (C j)ᵀ,
    ← ExteriorAlgebra.prod_ofFn_sum_smul_ι_mul_ι fun j ↦ C j]
  simp only [sum_sub_transpose_apply_smul_mul _ fun _ _ ↦ ExteriorAlgebra.ι_add_mul_swap _ _]
  simpa only [MultilinearMap.mkPiAlgebraFin_apply, RingHom.id_apply, prod_const, card_univ,
    Fintype.card_fin] using (MultilinearMap.mkPiAlgebraFin R N
      (ExteriorAlgebra R (Fin (2 * N) → R))).map_smul_univ (fun _ ↦ (2 : R)) _

/-- **The signed sum over permutations of an arbitrary matrix.** For every square matrix `C`
indexed by `Fin (2 * N)` over a commutative ring,
`∑ σ, sign σ * ∏ j, C (σ (2 j)) (σ (2 j + 1)) = N! * pfaffian (C - Cᵀ)`. -/
theorem sum_sign_mul_prod_eq_factorial_mul_pfaffian_sub_transpose
    (C : Matrix (Fin (2 * N)) (Fin (2 * N)) R) :
    ∑ σ : Perm (Fin (2 * N)), ((σ.sign : ℤ) : R) *
        ∏ j, C (σ (finSumFinInterleaveEquiv N (.inl j))) (σ (finSumFinInterleaveEquiv N (.inr j))) =
      N ! * (C - Cᵀ).pfaffian := by
  apply (Pi.basisFun R (Fin (2 * N))).smul_ιMulti_injective
  dsimp only
  rw [← ExteriorAlgebra.prod_ofFn_sum_smul_ι_mul_ι fun _ ↦ C, List.ofFn_const, List.prod_replicate,
    sum_apply_smul_mul_eq_sum_lt_sub_transpose _ (fun i j ↦ ExteriorAlgebra.ι_add_mul_swap _ _)
      fun i ↦ ExteriorAlgebra.ι_sq_zero _, ← factorial_smul_pairDividedPower
      (fun i j ↦ ExteriorAlgebra.ι_add_mul_swap _ _) (fun i ↦ ExteriorAlgebra.ι_sq_zero _)
      (fun p ↦ (C - Cᵀ) p.1 p.2),
    pairDividedPower_eq_pfaffian_smul_prod_ofFn _ (fun i ↦ ExteriorAlgebra.ι_sq_zero _),
    ExteriorAlgebra.ιMulti_apply, mul_smul, Nat.cast_smul_eq_nsmul]

/-- **The Pfaffian as a sum over permutations.** For a square matrix `A` indexed by `Fin (2 * N)`
with `Aᵀ = -A`, over a commutative ring,
`∑ σ, sign σ * ∏ j, A (σ (2 j)) (σ (2 j + 1)) = 2 ^ N * N! * pfaffian A`. The diagonal of `A` need
not vanish. -/
theorem sum_sign_mul_prod_eq_two_pow_mul_factorial_mul_pfaffian
    {A : Matrix (Fin (2 * N)) (Fin (2 * N)) R} (hA : Aᵀ = -A) :
    ∑ σ : Perm (Fin (2 * N)), ((σ.sign : ℤ) : R) *
        ∏ j, A (σ (finSumFinInterleaveEquiv N (.inl j))) (σ (finSumFinInterleaveEquiv N (.inr j))) =
      2 ^ N * N ! * A.pfaffian := by
  have h : A - Aᵀ = (2 : R) • A := by rw [hA, sub_neg_eq_add, two_smul]
  rw [sum_sign_mul_prod_eq_factorial_mul_pfaffian_sub_transpose, h, pfaffian_smul, Fintype.card_fin,
    Nat.mul_div_cancel_left _ two_pos]
  ring

/-- **Pairing the columns of a determinant.** For `2 N × N` matrices `U` and `V`, the determinant of
the `2 N × 2 N` matrix with columns `U₀, V₀, …, U_{N-1}, V_{N-1}`, times `2 ^ N`, is the signed sum
over permutations of the products over `j` of the `2 × 2` minors of the columns `U j` and `V j` in
the rows `σ (2 j)` and `σ (2 j + 1)`. -/
theorem two_pow_mul_det_fromCols_submatrix_finSumFinInterleaveEquiv
    (U V : Matrix (Fin (2 * N)) (Fin N) R) :
    2 ^ N * ((fromCols U V).submatrix id (finSumFinInterleaveEquiv N).symm).det =
      ∑ σ : Perm (Fin (2 * N)), ((σ.sign : ℤ) : R) *
        ∏ j, (U (σ (finSumFinInterleaveEquiv N (.inl j))) j *
            V (σ (finSumFinInterleaveEquiv N (.inr j))) j -
          U (σ (finSumFinInterleaveEquiv N (.inr j))) j *
            V (σ (finSumFinInterleaveEquiv N (.inl j))) j) := by
  have h := sum_sign_mul_prod_sub_transpose fun j : Fin N ↦ of fun i k ↦ U i j * V k j
  simp only [Matrix.sub_apply, transpose_apply, of_apply] at h
  rw [h, det_fromCols_submatrix_finSumFinInterleaveEquiv]

end Matrix
