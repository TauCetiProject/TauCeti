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
and `D` a real diagonal matrix with positive entries. The converse, that the entries of `D` are
positive in every such factorization, is `Matrix.PosDef.isUnit_and_pos_of_eq_LDL`.

## Main results

* `Matrix.PosDef.exists_unitary_diagonal`: a positive definite matrix is unitarily diagonalizable
  with positive eigenvalues.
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

end Matrix.PosDef
