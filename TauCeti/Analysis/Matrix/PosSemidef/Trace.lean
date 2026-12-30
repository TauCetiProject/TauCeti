/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Matrix.PosDef
import TauCeti.LinearAlgebra.Matrix.Trace.Basic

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
  let U : unitary (Matrix n n 𝕜) := hρ.isHermitian.eigenvectorUnitary
  let ev : n → ℝ := hρ.isHermitian.eigenvalues
  let D : Matrix n n 𝕜 := diagonal (RCLike.ofReal ∘ ev)
  let M : Matrix n n 𝕜 := (star U : Matrix _ _ 𝕜) * O * (U : Matrix _ _ 𝕜)
  have hspec : ρ = (U : Matrix _ _ 𝕜) * D * (star U : Matrix _ _ 𝕜) := by
    simpa only [Unitary.conjStarAlgAut_apply, D] using hρ.isHermitian.spectral_theorem
  have hcyc : (O * ρ).trace = (M * D).trace := by
    rw [hspec]
    calc (O * ((U : Matrix _ _ 𝕜) * D * (star U : Matrix _ _ 𝕜))).trace
        = ((O * (U : Matrix _ _ 𝕜)) * D * (star U : Matrix _ _ 𝕜)).trace := by
          simp only [Matrix.mul_assoc]
      _ = ((star U : Matrix _ _ 𝕜) * (O * (U : Matrix _ _ 𝕜)) * D).trace :=
          trace_mul_cycle _ _ _
      _ = (M * D).trace := by simp only [M, Matrix.mul_assoc]
  have hnum_eq : (O * ρ).trace = ∑ i, M i i * (ev i : 𝕜) := by
    rw [hcyc, trace_mul_diagonal]
    rfl
  have htr_eq : ρ.trace = ((∑ i, ev i : ℝ) : 𝕜) := by
    rw [hρ.isHermitian.trace_eq_sum_eigenvalues, RCLike.ofReal_sum]
  have hsum_nonneg : 0 ≤ ∑ i, ev i :=
    Finset.sum_nonneg fun i _ ↦ hρ.eigenvalues_nonneg i
  have hMnorm : ‖M‖ = ‖O‖ := by
    dsimp only [M]
    rw [CStarRing.norm_mul_coe_unitary, ← Unitary.coe_star, CStarRing.norm_coe_unitary_mul]
  rw [hnum_eq, htr_eq, RCLike.norm_ofReal, abs_of_nonneg hsum_nonneg]
  calc ‖∑ i, M i i * (ev i : 𝕜)‖ ≤ ∑ i, ‖M i i * (ev i : 𝕜)‖ := norm_sum_le _ _
    _ = ∑ i, ‖M i i‖ * ev i := Finset.sum_congr rfl fun i _ ↦ by
      rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (hρ.eigenvalues_nonneg i)]
    _ ≤ ∑ i, ‖M‖ * ev i := Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (M.norm_apply_le_l2_opNorm i i) (hρ.eigenvalues_nonneg i)
    _ = ‖O‖ * ∑ i, ev i := by rw [← Finset.mul_sum, hMnorm]

end Matrix
