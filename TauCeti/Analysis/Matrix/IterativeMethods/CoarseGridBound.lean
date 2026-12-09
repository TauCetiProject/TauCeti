/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Analysis.Matrix.IterativeMethods.TwoGrid

/-!
# The coarse-grid bound for multigrid convergence

A lower norm bound on prolongation controls the norm of the coarse solve
`A_ℓ⁻¹ r_ℓ A_{ℓ+1} S^ν` after pre-smoothing. This estimate bounds the perturbation of the
two-grid iteration matrix caused by replacing the exact coarse solve with recursive cycles.

## Main result

* `TauCeti.LevelHierarchy.norm_coarseSolve_le`: if `‖S^ν‖ ≤ C_S`, `0 ≤ C_p` and
  `‖x‖ ≤ C_p ‖p x‖` for all coarse vectors, then
  `‖A_ℓ⁻¹ r_ℓ A_{ℓ+1} S^ν‖ ≤ C_p (C_S + ‖M^TG(ν, 0)‖)`.

Matrix norms are Euclidean operator norms; vector norms are those of `EuclideanSpace`.

## References

* Wolfgang Hackbusch, *Iterative Solution of Large Sparse Systems of Equations*, second edition,
  Applied Mathematical Sciences 95, Springer, 2016: Lemma 11.39 and (11.67a–c), p. 302.
-/

public section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace TauCeti.LevelHierarchy

variable {𝕜 : Type*} [RCLike 𝕜] (H : LevelHierarchy 𝕜)

/-- **The coarse-grid bound** (Hackbusch, Lemma 11.39). If the smoother power has norm at most
`C_S`, and prolongation satisfies `‖x‖ ≤ C_p ‖p x‖` on coarse vectors for `C_p ≥ 0`, then
`‖A_ℓ⁻¹ r_ℓ A_{ℓ+1} S^ν‖ ≤ C_p (C_S + ‖M^TG(ν, 0)‖)`. -/
theorem norm_coarseSolve_le {ℓ ν : ℕ} {C_S C_p : ℝ} (hCp : 0 ≤ C_p)
    (hS : ‖H.smoother (ℓ + 1) ^ ν‖ ≤ C_S)
    (hp : ∀ x : EuclideanSpace 𝕜 (Fin (H.size ℓ)),
      ‖x‖ ≤ C_p * ‖WithLp.toLp 2 (H.prol ℓ *ᵥ WithLp.ofLp x)‖) :
    ‖(H.A ℓ)⁻¹ * H.restr ℓ * H.A (ℓ + 1) * H.smoother (ℓ + 1) ^ ν‖ ≤
      C_p * (C_S + ‖H.twoGridMatrix ν 0 ℓ‖) := by
  let B := (H.A ℓ)⁻¹ * H.restr ℓ * H.A (ℓ + 1) * H.smoother (ℓ + 1) ^ ν
  have hPB : ‖H.prol ℓ * B‖ ≤ C_S + ‖H.twoGridMatrix ν 0 ℓ‖ := by
    calc
      ‖H.prol ℓ * B‖ = ‖H.smoother (ℓ + 1) ^ ν - H.twoGridMatrix ν 0 ℓ‖ := by
        simp [B, twoGridMatrix_def, coarseCorrection_def, Matrix.sub_mul, Matrix.mul_assoc]
      _ ≤ ‖H.smoother (ℓ + 1) ^ ν‖ + ‖H.twoGridMatrix ν 0 ℓ‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add hS le_rfl
  -- Apply the lower bound for prolongation to the coarse solve of each fine vector.
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by
    have hCS := (norm_nonneg _).trans hS
    positivity) fun x ↦ ?_
  simp only [LinearEquiv.trans_apply, LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply]
  calc
    ‖WithLp.toLp 2 (B *ᵥ WithLp.ofLp x)‖ ≤
        C_p * ‖WithLp.toLp 2 ((H.prol ℓ * B) *ᵥ WithLp.ofLp x)‖ := by
      simpa only [WithLp.ofLp_toLp, Matrix.mulVec_mulVec] using
        hp (WithLp.toLp 2 (B *ᵥ WithLp.ofLp x))
    _ ≤ C_p * (‖H.prol ℓ * B‖ * ‖x‖) := by
      simpa only [PiLp.coe_symm_continuousLinearEquiv] using
        mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mulVec (H.prol ℓ * B) x) hCp
    _ ≤ C_p * (C_S + ‖H.twoGridMatrix ν 0 ℓ‖) * ‖x‖ := by
      rw [mul_assoc]
      gcongr

end TauCeti.LevelHierarchy
