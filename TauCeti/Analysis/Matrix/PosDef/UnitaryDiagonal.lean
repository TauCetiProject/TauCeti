/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.PosDef

/-!
# Unitary diagonalization of positive definite matrices

Let `𝕜` be `ℝ` or `ℂ`. A positive definite matrix `A` over `𝕜` is `U * D * Uᴴ` with `U` unitary
and `D` a real diagonal matrix with positive entries. Conversely, whenever a positive definite
matrix is written as `U * D * Uᴴ` with `D` real diagonal, the entries of `D` are positive (and
`U` is invertible).

## Main results

* `Matrix.PosDef.exists_unitary_diagonal`: a positive definite matrix is unitarily diagonalizable
  with positive eigenvalues.
* `Matrix.PosDef.pos_of_eq_mul_diagonal_mul_conjTranspose`: if a positive definite matrix is
  `U * D * Uᴴ` with `D` real diagonal, then the entries of `D` are positive.
-/

public section

open scoped ComplexOrder

namespace Matrix.PosDef

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜] {A : Matrix n n 𝕜}

/-- A positive definite matrix is unitarily diagonalizable with positive eigenvalues. -/
theorem exists_unitary_diagonal (hA : A.PosDef) :
    ∃ (U : Matrix n n 𝕜) (d : n → ℝ), U ∈ unitary (Matrix n n 𝕜) ∧ (∀ i, 0 < d i) ∧
      A = U * diagonal (fun i ↦ (d i : 𝕜)) * Uᴴ := by
  refine ⟨hA.1.eigenvectorUnitary, hA.1.eigenvalues, hA.1.eigenvectorUnitary.property,
    hA.eigenvalues_pos, ?_⟩
  conv_lhs => rw [hA.1.spectral_theorem, Unitary.conjStarAlgAut_apply]
  simp [Matrix.star_eq_conjTranspose, Function.comp_def]

/-- If a positive definite matrix is `U * D * Uᴴ` with `D` a real diagonal matrix, then the
diagonal entries of `D` are positive. No hypothesis on `U` is needed: it is invertible because
the product is. -/
theorem pos_of_eq_mul_diagonal_mul_conjTranspose (hA : A.PosDef) {U : Matrix n n 𝕜}
    {d : n → ℝ} (hAd : A = U * diagonal (fun i ↦ (d i : 𝕜)) * Uᴴ) (i : n) : 0 < d i := by
  have hU : IsUnit U := by
    have h := (isUnit_iff_isUnit_det A).1 hA.isUnit
    rw [hAd, det_mul, det_mul] at h
    exact (isUnit_iff_isUnit_det U).2 (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left h))
  rw [hAd, ← Matrix.star_eq_conjTranspose, Matrix.IsUnit.posDef_star_right_conjugate_iff hU] at hA
  exact_mod_cast Matrix.posDef_diagonal_iff.mp hA i

end Matrix.PosDef
