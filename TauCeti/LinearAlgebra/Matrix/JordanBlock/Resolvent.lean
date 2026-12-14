/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import TauCeti.LinearAlgebra.Matrix.JordanBlock.Polynomial
import Mathlib.Algebra.Ring.GeomSum
import TauCeti.LinearAlgebra.Matrix.SuperdiagonalShift

/-!
# Resolvents of Jordan blocks

The finite geometric series in the nilpotent superdiagonal shift gives the resolvent of a
Jordan block. Conjugating a block diagonal matrix transports its resolvent block by block.

## Main results

* `TauCeti.inv_smul_one_sub_jordanBlock_apply`: the resolvent of a Jordan block.
* `TauCeti.inv_smul_one_sub_conj_reindex_blockDiagonal'`: the resolvent of a matrix in block
  diagonal form after a change of basis.

## References

* The resolvent of a Jordan block follows B. Braams, `lean-NASC`,
  https://github.com/bjbraams/lean-NASC, file
  `NASC/MatrixFunctions/FunctionalCalculusAndEquations.lean`.
-/

public section

open Matrix Polynomial

namespace TauCeti

variable {K : Type*} [Field K]

private theorem smul_one_sub_jordanBlock_mul_aeval {k : ℕ} {z μ : K} (h : z ≠ μ) :
    (z • (1 : Matrix (Fin k) (Fin k) K) - jordanBlock k μ) *
      aeval (superdiagonalShift k : Matrix (Fin k) (Fin k) K)
        (∑ m ∈ Finset.range k, C ((z - μ)⁻¹ ^ (m + 1)) * X ^ m) = 1 := by
  have hzJ : z • (1 : Matrix (Fin k) (Fin k) K) - jordanBlock k μ =
      aeval (superdiagonalShift k : Matrix (Fin k) (Fin k) K) (C (z - μ) - X) := by
    rw [jordanBlock_eq_algebraMap_add_superdiagonalShift, map_sub, aeval_C, aeval_X,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, sub_smul]
    abel
  have hsum : (∑ m ∈ Finset.range k, C ((z - μ)⁻¹ ^ (m + 1)) * X ^ m) =
      C (z - μ)⁻¹ * ∑ m ∈ Finset.range k, (C (z - μ)⁻¹ * X) ^ m := by
    simp only [Finset.mul_sum, pow_succ' (z - μ)⁻¹, map_mul, map_pow, mul_pow, mul_assoc]
  have hfactor : (C (z - μ) - X) * C (z - μ)⁻¹ = 1 - C (z - μ)⁻¹ * X := by
    rw [sub_mul, ← C_mul, mul_inv_cancel₀ (sub_ne_zero.2 h), C_1, mul_comm X]
  rw [hzJ, ← map_mul, hsum, ← mul_assoc, hfactor, mul_neg_geom_sum, mul_pow]
  simp [superdiagonalShift_pow_self]

/-- Away from its eigenvalue, `z I - J_k(μ)` is invertible. -/
theorem isUnit_smul_one_sub_jordanBlock {k : ℕ} {z μ : K} (h : z ≠ μ) :
    IsUnit (z • (1 : Matrix (Fin k) (Fin k) K) - jordanBlock k μ) :=
  (isUnit_iff_isUnit_det _).2 (isUnit_det_of_right_inverse (smul_one_sub_jordanBlock_mul_aeval h))

/-- **The resolvent of a Jordan block.** The inverse of `z I - J_k(μ)` is the upper triangular
Toeplitz matrix with entry `(z - μ)⁻¹ ^ (j - i + 1)` at `(i, j)` for `i ≤ j`. For `z = μ` both
sides vanish: `z I - J_k(μ)` is nilpotent, so its `Matrix.inv` is `0`, and `0⁻¹ = 0`. -/
@[simp] theorem inv_smul_one_sub_jordanBlock_apply {k : ℕ} (z μ : K) (i j : Fin k) :
    (z • (1 : Matrix (Fin k) (Fin k) K) - jordanBlock k μ)⁻¹ i j =
      if i ≤ j then (z - μ)⁻¹ ^ ((j : ℕ) - i + 1) else 0 := by
  rcases eq_or_ne z μ with rfl | h
  · rcases k with _ | k
    · exact i.elim0
    have hN : z • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) K) - jordanBlock (k + 1) z =
        -superdiagonalShift (k + 1) := by
      rw [jordanBlock_eq_algebraMap_add_superdiagonalShift, Algebra.algebraMap_eq_smul_one]
      abel
    rw [hN, nonsing_inv_apply_not_isUnit _ fun hu ↦
      (isNilpotent_superdiagonalShift (k + 1)).neg.not_isUnit ((isUnit_iff_isUnit_det _).2 hu)]
    simp
  rw [inv_eq_right_inv (smul_one_sub_jordanBlock_mul_aeval h), aeval_superdiagonalShift_apply]
  split_ifs with hij
  · simp only [finsetSum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single ((j : ℕ) - i)]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · intro hb
      simp at hb
      omega
  · rfl

/-- **The resolvent after a change of basis.** If `A = Z (⊕ₖ Jₖ) Z⁻¹` for an invertible `Z` and
blocks `Jₖ` with `z I - Jₖ` invertible, then `(z I - A)⁻¹ = Z (⊕ₖ (z I - Jₖ)⁻¹) Z⁻¹`. -/
theorem inv_smul_one_sub_conj_reindex_blockDiagonal' {n ι : Type*} [Fintype n] [DecidableEq n]
    [Finite ι] [DecidableEq ι] {m : ι → Type*} [∀ k, Fintype (m k)] [∀ k, DecidableEq (m k)]
    (e : (Σ k, m k) ≃ n) {Z : Matrix n n K} (hZ : IsUnit Z) (J : ∀ k, Matrix (m k) (m k) K)
    {z : K} (hJ : ∀ k, IsUnit (z • (1 : Matrix (m k) (m k) K) - J k)) :
    (z • (1 : Matrix n n K) - Z * reindex e e (blockDiagonal' J) * Z⁻¹)⁻¹ =
      Z * reindex e e (blockDiagonal' fun k ↦ (z • (1 : Matrix (m k) (m k) K) - J k)⁻¹) * Z⁻¹ := by
  have := Fintype.ofFinite ι
  have hZd := (isUnit_iff_isUnit_det Z).1 hZ
  have hsub : z • (1 : Matrix n n K) - Z * reindex e e (blockDiagonal' J) * Z⁻¹ =
      Z * reindex e e (blockDiagonal' (z • 1 - J)) * Z⁻¹ := by
    rw [blockDiagonal'_sub, blockDiagonal'_smul, blockDiagonal'_one, ← coe_reindexAlgEquiv K K e,
      map_sub, map_smul, map_one]
    simp [Matrix.mul_sub, Matrix.sub_mul, mul_nonsing_inv Z hZd]
  have h1 : (fun k ↦ (z • 1 - J : ∀ k, Matrix (m k) (m k) K) k *
      (z • (1 : Matrix (m k) (m k) K) - J k)⁻¹) = 1 :=
    funext fun k ↦ mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 (hJ k))
  refine inv_eq_right_inv ?_
  rw [hsub]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Z⁻¹ Z, nonsing_inv_mul Z hZd, Matrix.one_mul,
    ← Matrix.mul_assoc (reindex e e _), ← coe_reindexAlgEquiv K K e, ← map_mul,
    ← blockDiagonal'_mul]
  rw [h1, blockDiagonal'_one, map_one, Matrix.one_mul, mul_nonsing_inv Z hZd]

end TauCeti
