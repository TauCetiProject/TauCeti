/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Rectangular matrices acting bijectively

A rectangular matrix `M : Matrix m n R` over a semiring acts bijectively on vectors exactly when it
has a two-sided inverse `N : Matrix n m R`, with `M * N = 1` and `N * M = 1`
(`Matrix.bijective_mulVec_iff_exists_mul_eq_one_and_mul_eq_one`). Applying a ring homomorphism to
the entries preserves the two identities, so it preserves bijectivity
(`Matrix.bijective_mulVec_map`).

A weaker condition suffices: if `M * N` and `N * M` are both invertible square matrices for some
`N`, then `M` acts bijectively
(`Matrix.bijective_mulVec_of_isUnit_mul_of_isUnit_mul`). This is the form in which invertibility
of a matrix is lifted from a quotient ring: there `N` is a lift of an inverse of the reduction of
`M`, and the two products are square matrices reducing to the identity. No square matrix and no
determinant of `M` itself is involved, so the index types need not be identified.

## Main results

* `Matrix.bijective_mulVec_iff_exists_mul_eq_one_and_mul_eq_one`: a matrix acts bijectively
  exactly when it has a two-sided inverse.
* `Matrix.bijective_mulVec_map`: a ring homomorphism applied to the entries preserves
  bijectivity.
* `Matrix.bijective_mulVec_of_isUnit_mul_of_isUnit_mul`: a matrix `M` acts bijectively when
  `M * N` and `N * M` are invertible for some `N`.
-/

public section

namespace Matrix

variable {m n : Type*}

/-- **A rectangular matrix acts bijectively exactly when it has a two-sided inverse.** -/
theorem bijective_mulVec_iff_exists_mul_eq_one_and_mul_eq_one [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {R : Type*} [Semiring R] {M : Matrix m n R} :
    Function.Bijective M.mulVec ↔ ∃ N : Matrix n m R, M * N = 1 ∧ N * M = 1 := by
  refine ⟨fun h => ?_, fun ⟨N, hMN, hNM⟩ => ⟨fun v w hvw => ?_, fun v => ⟨N *ᵥ v, ?_⟩⟩⟩
  · obtain ⟨N, hMN⟩ := mulVec_surjective_iff_exists_right_inverse.mp h.2
    refine ⟨N, hMN, ext_of_mulVec_single fun i => h.1 ?_⟩
    rw [mulVec_mulVec, ← Matrix.mul_assoc, hMN, Matrix.one_mul, Matrix.one_mulVec]
  · simpa [mulVec_mulVec, hNM] using congrArg (N *ᵥ ·) hvw
  · rw [mulVec_mulVec, hMN, one_mulVec]

/-- **A ring homomorphism applied to the entries preserves bijectivity.** If `M` acts
bijectively, so does the matrix of the images of its entries under `f`. -/
theorem bijective_mulVec_map [Finite m] [Fintype n] {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) {M : Matrix m n R} (hM : Function.Bijective M.mulVec) :
    Function.Bijective (M.map f).mulVec := by
  classical
  cases nonempty_fintype m
  obtain ⟨N, hMN, hNM⟩ := bijective_mulVec_iff_exists_mul_eq_one_and_mul_eq_one.mp hM
  refine bijective_mulVec_iff_exists_mul_eq_one_and_mul_eq_one.mpr ⟨N.map f, ?_, ?_⟩
  · rw [← Matrix.map_mul, hMN, Matrix.map_one _ f.map_zero f.map_one]
  · rw [← Matrix.map_mul, hNM, Matrix.map_one _ f.map_zero f.map_one]

/-- **Invertible products make a matrix act bijectively.** If `M * N` and `N * M` are both
invertible square matrices, then `M` acts bijectively: `N (M N)⁻¹` is a right inverse of `M` and
`(N M)⁻¹ N` a left inverse. -/
theorem bijective_mulVec_of_isUnit_mul_of_isUnit_mul [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] {R : Type*} [Semiring R] {M : Matrix m n R} {N : Matrix n m R}
    (hMN : IsUnit (M * N)) (hNM : IsUnit (N * M)) :
    Function.Bijective M.mulVec := by
  obtain ⟨B, hB⟩ := hMN.exists_right_inv
  obtain ⟨A, hA⟩ := hNM.exists_left_inv
  refine ⟨fun v w hvw => ?_, fun v => ⟨N *ᵥ (B *ᵥ v), ?_⟩⟩
  · have h := congrArg (fun u => A *ᵥ (N *ᵥ u)) hvw
    simpa only [mulVec_mulVec, ← Matrix.mul_assoc, hA, one_mulVec] using h
  · rw [mulVec_mulVec, mulVec_mulVec, hB, one_mulVec]

end Matrix
