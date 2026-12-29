/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.LinearAlgebra.Matrix.Diagonal
public import TauCeti.Analysis.Normed.Lp.PiLp.Matrix.CLM
import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import TauCeti.Analysis.Normed.Lp.PiLp.ExponentComparison
import TauCeti.Analysis.Normed.Lp.PiLp.Holder

/-!
# Diagonal matrices between finite `Lᵖ` products

For a finite family `σ` of scalars, `TauCeti.matrixCLM q p (Matrix.diagonal σ)` is the diagonal
operator `D_σ x = (σᵢ xᵢ)ᵢ` from `ℓ^q(ι)` to `ℓ^p(ι)`. Its rank is the number of nonzero `σᵢ`
(`TauCeti.rank_matrixCLM_diagonal`). Its norm depends on the order of the two exponents.

* If `p ≤ q` and `1/p = 1/r + 1/q`, Hölder's inequality gives `‖D_σ‖ ≤ ‖σ‖_r`
  (`TauCeti.norm_matrixCLM_diagonal_le`).
* If `q ≤ p`, then `‖D_σ‖ = max |σᵢ|` (`TauCeti.norm_matrixCLM_diagonal_of_le`).
-/

public section

open scoped ENNReal
open WithLp (toLp ofLp)

namespace TauCeti

variable {𝕜 ι : Type*} [NontriviallyNormedField 𝕜] [Fintype ι] [DecidableEq ι] {p q : ℝ≥0∞}

/-- The rank of a diagonal operator between finite `Lᵖ` products is the number of nonzero diagonal
entries. -/
theorem rank_matrixCLM_diagonal [DecidableEq 𝕜] (σ : ι → 𝕜) :
    (matrixCLM q p (Matrix.diagonal σ)).rank = Fintype.card {i // σ i ≠ 0} := by
  have h : (matrixCLM q p (Matrix.diagonal σ)).toLinearMap =
      (WithLp.linearEquiv p 𝕜 (ι → 𝕜)).symm.toLinearMap ∘ₗ
        (Matrix.diagonal σ).mulVecLin ∘ₗ (WithLp.linearEquiv q 𝕜 (ι → 𝕜)).toLinearMap := by
    ext x : 1
    simp [Matrix.toLpLin_apply]
  rw [h, LinearMap.rank, LinearMap.range_comp, LinearEquiv.range_comp,
    LinearEquiv.rank_map_eq, ← LinearMap.rank, LinearMap.rank_diagonal]

variable [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- A diagonal operator from `ℓ^q` to `ℓ^p` has norm at most the `ℓ^r` norm of its diagonal, for
`1/p = 1/r + 1/q`. -/
theorem norm_matrixCLM_diagonal_le (r : ℝ≥0∞) [r.HolderTriple q p] (σ : ι → 𝕜) :
    ‖matrixCLM q p (Matrix.diagonal σ)‖ ≤ ‖toLp r σ‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (PiLp.norm_nonneg' _) fun x ↦ by
    have h : matrixCLM q p (Matrix.diagonal σ) x = toLp p fun i ↦ σ i • x i := by
      ext i; simp [Matrix.mulVec_diagonal]
    simpa [h] using PiLp.norm_toLp_smul_le r q (r := p) σ (ofLp x)

/-- A diagonal operator from `ℓ^q` to `ℓ^p` with `q ≤ p` has as norm the largest modulus of its
diagonal entries. -/
theorem norm_matrixCLM_diagonal_of_le (hqp : q ≤ p) (σ : ι → 𝕜) :
    ‖matrixCLM q p (Matrix.diagonal σ)‖ = ‖σ‖ := by
  have hq : (1 : ℝ≥0∞) ≤ q := Fact.out
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ ?_)
  · refine (PiLp.norm_le_mul_of_forall_norm_le_mul (y := toLp p (ofLp x)) (C := ‖σ‖)
      fun i ↦ ?_).trans ?_
    · simpa [Matrix.mulVec_diagonal] using
        mul_le_mul_of_nonneg_right (norm_le_pi_norm σ i) (norm_nonneg (x i))
    · gcongr
      exact x.norm_toLp_ofLp_le_of_le (zero_lt_one.trans_le hq).ne' hqp
  · have h := (matrixCLM q p (Matrix.diagonal σ)).le_opNorm (PiLp.single q i (1 : 𝕜))
    rw [PiLp.norm_single, norm_one, mul_one] at h
    refine le_trans ?_ ((PiLp.norm_apply_le _ i).trans h)
    simp [Matrix.mulVec_diagonal]

end TauCeti
