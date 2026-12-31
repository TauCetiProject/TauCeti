/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
import TauCeti.Analysis.Matrix.Nuclear

/-!
# Trace bounds for positive semidefinite matrices

For a positive semidefinite matrix `ρ` over an `RCLike` field `𝕜`, the trace pairing with any
square matrix `O` satisfies `‖(O * ρ).trace‖ ≤ ‖O‖ * ‖ρ.trace‖` in the `ℓ²` operator norm
(`Matrix.PosSemidef.norm_trace_mul_le`).
-/

public section

open scoped ComplexOrder Matrix.Norms.L2Operator

namespace Matrix

/-- For a positive semidefinite matrix `ρ` over an `RCLike` field, the trace pairing with any
matrix `O` satisfies `‖(O * ρ).trace‖ ≤ ‖O‖ * ‖ρ.trace‖` in the `ℓ²` operator norm. -/
theorem PosSemidef.norm_trace_mul_le {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]
    {ρ : Matrix n n 𝕜} (hρ : ρ.PosSemidef) (O : Matrix n n 𝕜) :
    ‖(O * ρ).trace‖ ≤ ‖O‖ * ‖ρ.trace‖ := by
  have hpos : ρ.toEuclideanLin.IsPositive := isPositive_toEuclideanLin_iff.mpr hρ
  have hnuc : TauCeti.UnitarilyInvariantSeminorm.nuclear 𝕜 (EuclideanSpace 𝕜 n)
      (EuclideanSpace 𝕜 n) ρ.toEuclideanLin = RCLike.re ρ.trace := by
    rw [TauCeti.UnitarilyInvariantSeminorm.nuclear_apply,
      ← ρ.toEuclideanLin.sum_fin_singularValues (fun s ↦ s) rfl]
    simp_rw [← hpos.eigenvalues_eq_singularValues rfl]
    rw [← hpos.isSymmetric.re_trace_eq_sum_eigenvalues rfl,
      toEuclideanLin_eq_toLin_orthonormal, trace_toLin_eq]
  have hle := norm_trace_conjTranspose_mul_le_l2_opNorm_mul_nuclear Oᴴ ρ
  rw [conjTranspose_conjTranspose, l2_opNorm_conjTranspose, hnuc] at hle
  exact hle.trans (mul_le_mul_of_nonneg_left (RCLike.re_le_norm ρ.trace) (norm_nonneg O))

end Matrix
