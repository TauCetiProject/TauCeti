/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Order
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.ConjSqrt
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

/-!
# Weighted bounds in the Loewner order

For a positive definite weight `W` and a Hermitian matrix `B`, the product of their
Euclidean operator norms bounds `B` from above in the order scaled by `W⁻¹`.
This transfers a spectral norm estimate to a bound on a weighted quadratic form.
-/

public section

open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace Matrix

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- For positive definite `W` and Hermitian `B`, if `‖W‖ ‖B‖ ≤ c` in the Euclidean
operator norm, then `B ≤ c W⁻¹` in the Loewner order. -/
theorem PosDef.posSemidef_smul_inv_sub_of_norm_mul_le {W B : Matrix n n 𝕜}
    (hW : W.PosDef) (hB : B.IsHermitian) {c : ℝ} (hc : ‖W‖ * ‖B‖ ≤ c) :
    (c • W⁻¹ - B).PosSemidef := by
  let : NormedAlgebra ℝ (Matrix n n 𝕜) := Matrix.l2OpNormedAlgebraReal
  have hroot : ‖CFC.sqrt W‖ * ‖CFC.sqrt W‖ = ‖W‖ := by
    rw [CFC.norm_sqrt W hW.posSemidef.nonneg]
    exact Real.mul_self_sqrt (norm_nonneg W)
  have hnorm : ‖CFC.sqrt W * B * CFC.sqrt W‖ ≤ c := calc
    _ ≤ ‖CFC.sqrt W‖ * ‖B‖ * ‖CFC.sqrt W‖ := norm_mul₃_le
    _ = ‖W‖ * ‖B‖ := by rw [mul_right_comm, hroot]
    _ ≤ c := hc
  have hS := isHermitian_sqrt_mul_mul_sqrt W hB
  have hle : CFC.conjSqrt W B ≤ c • (1 : Matrix n n 𝕜) := by
    rw [CFC.conjSqrt_apply, Matrix.le_iff]
    exact (hS.posSemidef_smul_one_sub_iff c).2 fun i =>
      (Real.le_norm_self _).trans ((hS.norm_eigenvalues₀_le_l2_opNorm i).trans hnorm)
  have hWi := hW.isStrictlyPositive.ringInverse
  have h := CFC.conjSqrt_le_conjSqrt (c := Ring.inverse W) hle
  rw [CFC.conjSqrt_ringInverse_conjSqrt W B hW.isStrictlyPositive, map_smul,
    CFC.conjSqrt_one _ hWi.nonneg, ← Matrix.nonsing_inv_eq_ringInverse] at h
  exact Matrix.le_iff.mp h

end Matrix
