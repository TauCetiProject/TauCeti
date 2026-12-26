/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.Permanent
import TauCeti.Algebra.BigOperators.Module

/-!
# Determinants and permanents of Hadamard products with permuted rows

Let `M` and `A` be square matrices over a commutative ring (a commutative semiring is
enough for the identity with permanents only), and let `A.submatrix τ id` be `A` with its rows
permuted by `τ`. Summing the determinant or the permanent of the Hadamard product
`M ⊙ A.submatrix τ id` over all permutations `τ`, with or without the sign of `τ`, gives a product
of a determinant or permanent of `M` and one of `A`.

All four identities are cases of `TauCeti.sum_map_smul_sum_smul_mul_right`: the products
`∏ i, A (τ i) i` are summed against a character of the permutation group, and the products
`∏ i, M (σ i) i`, up to the sign of `σ`, are the weights.

## Main results

Here `A_τ` is `A.submatrix τ id`.

* `Matrix.sum_sign_smul_det_hadamard_submatrix`: `∑ τ, sign τ • det (M ⊙ A_τ) = per M * det A`.
* `Matrix.sum_sign_smul_permanent_hadamard_submatrix`:
  `∑ τ, sign τ • per (M ⊙ A_τ) = det M * det A`.
* `Matrix.sum_det_hadamard_submatrix`: `∑ τ, det (M ⊙ A_τ) = det M * per A`.
* `Matrix.sum_permanent_hadamard_submatrix`: `∑ τ, per (M ⊙ A_τ) = per M * per A`.
-/

public section

open Equiv Finset

namespace Matrix

variable {n R : Type*} [Fintype n] [DecidableEq n]

/-- The sum over all row permutations `τ` of `A` of the permanent of the Hadamard product
`M ⊙ A.submatrix τ id` is the product of the permanents of `M` and `A`. -/
theorem sum_permanent_hadamard_submatrix [CommSemiring R] (M A : Matrix n n R) :
    ∑ τ : Perm n, (M ⊙ A.submatrix τ id).permanent = M.permanent * A.permanent := by
  simpa [permanent, prod_mul_distrib] using
    TauCeti.sum_map_smul_sum_smul_mul_right (1 : Perm n →* R) univ id (fun σ ↦ ∏ i, M (σ i) i)
      (fun τ ↦ ∏ i, A (τ i) i) fun _ ↦ .all _ _

/-- The sign of a permutation as a character with values in `R`. -/
private def signHom (n R : Type*) [Fintype n] [DecidableEq n] [CommRing R] : Perm n →* R :=
  (Int.castRingHom R).toMonoidHom.comp ((Units.coeHom ℤ).comp Perm.sign)

private theorem signHom_apply [CommRing R] (σ : Perm n) :
    signHom n R σ = ((Perm.sign σ : ℤ) : R) := rfl

variable [CommRing R] (M A : Matrix n n R)

/-- The signed sum over all row permutations `τ` of `A` of the determinant of the Hadamard product
`M ⊙ A.submatrix τ id` is the permanent of `M` times the determinant of `A`. -/
theorem sum_sign_smul_det_hadamard_submatrix :
    ∑ τ : Perm n, Perm.sign τ • (M ⊙ A.submatrix τ id).det = M.permanent * A.det := by
  simpa [signHom_apply, Units.smul_def, permanent, det_apply', prod_mul_distrib, mul_assoc,
    ← mul_assoc (Int.cast _) (Int.cast _), ← Int.cast_mul, ← Units.val_mul] using
    TauCeti.sum_map_smul_sum_smul_mul_right (signHom n R) univ id
      (fun σ ↦ signHom n R σ * ∏ i, M (σ i) i) (fun τ ↦ ∏ i, A (τ i) i) fun _ ↦ .all _ _

/-- The signed sum over all row permutations `τ` of `A` of the permanent of the Hadamard product
`M ⊙ A.submatrix τ id` is the product of the determinants of `M` and `A`. -/
theorem sum_sign_smul_permanent_hadamard_submatrix :
    ∑ τ : Perm n, Perm.sign τ • (M ⊙ A.submatrix τ id).permanent =
      M.det * A.det := by
  simpa [signHom_apply, Units.smul_def, permanent, det_apply', prod_mul_distrib] using
    TauCeti.sum_map_smul_sum_smul_mul_right (signHom n R) univ id (fun σ ↦ ∏ i, M (σ i) i)
      (fun τ ↦ ∏ i, A (τ i) i) fun _ ↦ .all _ _

/-- The sum over all row permutations `τ` of `A` of the determinant of the Hadamard product
`M ⊙ A.submatrix τ id` is the determinant of `M` times the permanent of `A`. -/
theorem sum_det_hadamard_submatrix :
    ∑ τ : Perm n, (M ⊙ A.submatrix τ id).det = M.det * A.permanent := by
  simpa [signHom_apply, Units.smul_def, permanent, det_apply', prod_mul_distrib, mul_assoc] using
    TauCeti.sum_map_smul_sum_smul_mul_right (1 : Perm n →* R) univ id
      (fun σ ↦ signHom n R σ * ∏ i, M (σ i) i) (fun τ ↦ ∏ i, A (τ i) i) fun _ ↦ .all _ _

end Matrix
