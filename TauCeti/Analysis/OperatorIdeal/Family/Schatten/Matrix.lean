/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Invariance
public import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Schatten gauges of matrices

A square matrix `A` acts on `ℓ²_n` as the operator `Matrix.toEuclideanCLM A`. By the ideal
property of the extended Schatten gauge, `‖B A C‖_p ≤ ‖A‖_p` when `B` and `C` are contractions
for the `ℓ²` operator norm (`TauCeti.schattenGauge_toEuclideanCLM_mul_mul_le`). Consequently the
Schatten gauge of a matrix is invariant under multiplication by unimodular diagonal matrices on
both sides (`TauCeti.schattenGauge_toEuclideanCLM_diagonal_mul_mul_diagonal`) and under a
simultaneous permutation of the rows and columns
(`TauCeti.schattenGauge_toEuclideanCLM_submatrix_equiv`).
-/

public section

open Matrix
open scoped ENNReal Matrix.Norms.L2Operator

namespace TauCeti

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- Multiplication by `ℓ²` contractions on both sides does not increase the Schatten gauge of a
matrix acting on `ℓ²_n`. -/
theorem schattenGauge_toEuclideanCLM_mul_mul_le {B C : Matrix n n 𝕜} (hB : ‖B‖ ≤ 1)
    (hC : ‖C‖ ≤ 1) (A : Matrix n n 𝕜) :
    schattenGauge p (toEuclideanCLM (𝕜 := 𝕜) (B * A * C)) ≤
      schattenGauge p (toEuclideanCLM (𝕜 := 𝕜) A) := by
  rw [map_mul, map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.comp_assoc]
  exact schattenGauge_comp_comp_le_of_norm_le_one p
    (by rwa [l2_opNorm_toEuclideanCLM]) (by rwa [l2_opNorm_toEuclideanCLM]) _

/-- The Schatten gauge of a matrix acting on `ℓ²_n` is invariant under multiplication by
unimodular diagonal matrices on both sides. -/
theorem schattenGauge_toEuclideanCLM_diagonal_mul_mul_diagonal {u v : n → 𝕜}
    (hu : ∀ i, ‖u i‖ = 1) (hv : ∀ j, ‖v j‖ = 1) (A : Matrix n n 𝕜) :
    schattenGauge p (toEuclideanCLM (𝕜 := 𝕜) (diagonal u * A * diagonal v)) =
      schattenGauge p (toEuclideanCLM (𝕜 := 𝕜) A) :=
  apply_diagonal_mul_mul_diagonal_eq_of_mul_mul_le
    (f := fun A ↦ schattenGauge p (toEuclideanCLM (𝕜 := 𝕜) A))
    (fun _ _ _ hB hC ↦ schattenGauge_toEuclideanCLM_mul_mul_le p hB hC _) hu hv A

/-- The Schatten gauge of a matrix acting on `ℓ²_n` is invariant under a simultaneous permutation
of the rows and columns. -/
@[simp]
theorem schattenGauge_toEuclideanCLM_submatrix_equiv (e : n ≃ n) (A : Matrix n n 𝕜) :
    schattenGauge p (toEuclideanCLM (𝕜 := 𝕜) (A.submatrix e e)) =
      schattenGauge p (toEuclideanCLM (𝕜 := 𝕜) A) :=
  apply_submatrix_equiv_eq_of_mul_mul_le
    (f := fun A ↦ schattenGauge p (toEuclideanCLM (𝕜 := 𝕜) A))
    (fun _ _ _ hB hC ↦ schattenGauge_toEuclideanCLM_mul_mul_le p hB hC _) e A

end TauCeti
