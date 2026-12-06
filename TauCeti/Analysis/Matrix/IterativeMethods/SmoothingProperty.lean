/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Analysis.Matrix.IterativeMethods.Richardson
public import TauCeti.Analysis.Matrix.IterativeMethods.TwoGrid
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# The smoothing and approximation properties and two-grid convergence

Hackbusch's convergence proof for the two-grid method separates two estimates. The *smoothing
property* of a level hierarchy says that `ν` smoothing steps make the residual small relative to
the scale of the system: `‖A_ℓ S_ℓ^ν‖ ≤ η(ν) ‖A_ℓ‖` at every fine level, for a nonnegative
function `η` tending to `0`. The *approximation property* says that the coarse-grid inverse
approximates the fine-grid inverse to the inverse scale of the system:
`‖A_ℓ‖ ‖A_ℓ⁻¹ - p_{ℓ-1} A_{ℓ-1}⁻¹ r_{ℓ-1}‖ ≤ C_A` at every fine level. Neither estimate involves
the other's operator, and the factorization `M^TG(ν, 0) = (A⁻¹ - p A_c⁻¹ r) (A S^ν)` of the two-grid
matrix combines them into the level-independent bound `‖M^TG(ν, 0)‖ ≤ C_A η(ν)`. In particular,
enough smoothing steps make the two-grid method contract by any prescribed factor, uniformly in
the level.

The smoothing property holds for Richardson's iteration with damping `‖A_ℓ‖⁻¹` on a hierarchy of
positive semidefinite matrices, with Hackbusch's smoothing function `η₀`.

All norms are the `ℓ²` operator norms of the scoped instance `Matrix.Norms.L2Operator`.

## Main definitions

* `TauCeti.LevelHierarchy.HasSmoothingProperty H η`: `η ≥ 0`, `η(ν) → 0`, and
  `‖A_{ℓ+1} S_{ℓ+1}^ν‖ ≤ η(ν) ‖A_{ℓ+1}‖` at every fine level `ℓ + 1`.
* `TauCeti.LevelHierarchy.HasApproximationProperty H C_A`:
  `‖A_{ℓ+1}‖ ‖A_{ℓ+1}⁻¹ - p_ℓ A_ℓ⁻¹ r_ℓ‖ ≤ C_A` at every fine level `ℓ + 1`.

## Main results

* `TauCeti.LevelHierarchy.norm_twoGridMatrix_zero_le`: at one level, the smoothing and
  approximation estimates give `‖M^TG(ν, 0)‖ ≤ C_A η(ν)`.
* `TauCeti.LevelHierarchy.norm_twoGridMatrix_le`: **two-grid convergence**. Under the smoothing
  and approximation properties, `‖M^TG(ν, 0)‖ ≤ C_A η(ν)` at every level, and for every `ζ > 0`
  there is `ν₀` with `‖M^TG(ν, 0)‖ ≤ ζ` for all `ν ≥ ν₀` and all levels.
* `TauCeti.LevelHierarchy.hasSmoothingProperty_richardson`: Richardson's iteration with damping
  `‖A_ℓ‖⁻¹` on positive semidefinite level matrices has the smoothing property with `η₀`.

## References

* Wolfgang Hackbusch, *Iterative Solution of Large Sparse Systems of Equations*, second edition,
  Applied Mathematical Sciences 95, Springer, 2016: Definition 11.25 with (11.58a–c), p. 294, for
  the smoothing property; (11.55a,b), p. 293, and Theorem 11.27, p. 294, for Richardson's
  iteration; (11.63), p. 298, for the approximation property; and Theorem 11.35, p. 301, for
  two-grid convergence.
* The two-grid bound `‖(1 - B A) S^ν‖ ≤ C_A η(ν)` for a unit `A` of a normed ring is
  `NASC.norm_twoGrid_le` in Bastiaan J. Braams's lean-NASC, `NASC/Multilevel.lean` at commit
  609a366 (https://github.com/bjbraams/lean-NASC).
-/

public section

open Filter Topology
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace TauCeti

namespace LevelHierarchy

variable {𝕜 : Type*} [RCLike 𝕜] (H : LevelHierarchy 𝕜)

/-- The **smoothing property** of a level hierarchy (Hackbusch, Definition 11.25, with no upper
bound on the number of smoothing steps): the smoothing function `η` is nonnegative and tends to
`0`, and `ν` smoothing steps satisfy `‖A_{ℓ+1} S_{ℓ+1}^ν‖ ≤ η(ν) ‖A_{ℓ+1}‖` at every fine level
`ℓ + 1`. -/
structure HasSmoothingProperty (η : ℕ → ℝ) : Prop where
  /-- The smoothing function is nonnegative. -/
  nonneg : ∀ ν, 0 ≤ η ν
  /-- The smoothing function tends to `0`. -/
  tendsto : Tendsto η atTop (𝓝 0)
  /-- The smoothing estimate `‖A_{ℓ+1} S_{ℓ+1}^ν‖ ≤ η(ν) ‖A_{ℓ+1}‖` at every fine level. -/
  norm_mul_smoother_pow_le :
    ∀ ν ℓ, ‖H.A (ℓ + 1) * H.smoother (ℓ + 1) ^ ν‖ ≤ η ν * ‖H.A (ℓ + 1)‖

/-- The **approximation property** of a level hierarchy (Hackbusch, (11.63)), written without
division: `‖A_{ℓ+1}‖ ‖A_{ℓ+1}⁻¹ - p_ℓ A_ℓ⁻¹ r_ℓ‖ ≤ C_A` at every fine level `ℓ + 1`. -/
structure HasApproximationProperty (C_A : ℝ) : Prop where
  /-- The approximation estimate at every fine level. -/
  norm_mul_norm_le :
    ∀ ℓ, ‖H.A (ℓ + 1)‖ * ‖(H.A (ℓ + 1))⁻¹ - H.prol ℓ * (H.A ℓ)⁻¹ * H.restr ℓ‖ ≤ C_A

variable {H}

/-- A larger constant keeps the approximation property. -/
theorem HasApproximationProperty.mono {C C' : ℝ} (h : H.HasApproximationProperty C)
    (hC : C ≤ C') : H.HasApproximationProperty C' :=
  ⟨fun ℓ ↦ (h.norm_mul_norm_le ℓ).trans hC⟩

/-- **The one-level two-grid bound** (Hackbusch, proof of Theorem 11.35). If the fine matrix
`A_{ℓ+1}` is invertible, `‖A_{ℓ+1} S_{ℓ+1}^ν‖ ≤ η ‖A_{ℓ+1}‖` with `η ≥ 0` and
`‖A_{ℓ+1}‖ ‖A_{ℓ+1}⁻¹ - p_ℓ A_ℓ⁻¹ r_ℓ‖ ≤ C_A`, then `‖M^TG(ν, 0)‖ ≤ C_A η`. -/
theorem norm_twoGridMatrix_zero_le {ν ℓ : ℕ} {η C_A : ℝ} (hunit : IsUnit (H.A (ℓ + 1)))
    (hη : 0 ≤ η)
    (hS : ‖H.A (ℓ + 1) * H.smoother (ℓ + 1) ^ ν‖ ≤ η * ‖H.A (ℓ + 1)‖)
    (hA : ‖H.A (ℓ + 1)‖ * ‖(H.A (ℓ + 1))⁻¹ - H.prol ℓ * (H.A ℓ)⁻¹ * H.restr ℓ‖ ≤ C_A) :
    ‖H.twoGridMatrix ν 0 ℓ‖ ≤ C_A * η := by
  rw [H.twoGridMatrix_zero_eq ν ℓ hunit]
  calc _ ≤ ‖(H.A (ℓ + 1))⁻¹ - H.prol ℓ * (H.A ℓ)⁻¹ * H.restr ℓ‖ *
        ‖H.A (ℓ + 1) * H.smoother (ℓ + 1) ^ ν‖ := norm_mul_le _ _
    _ ≤ ‖(H.A (ℓ + 1))⁻¹ - H.prol ℓ * (H.A ℓ)⁻¹ * H.restr ℓ‖ * (η * ‖H.A (ℓ + 1)‖) := by
        gcongr
    _ = (‖H.A (ℓ + 1)‖ * ‖(H.A (ℓ + 1))⁻¹ - H.prol ℓ * (H.A ℓ)⁻¹ * H.restr ℓ‖) * η := by ring
    _ ≤ C_A * η := by gcongr

/-- **Two-grid convergence** (Hackbusch, Theorem 11.35). If every fine level matrix is
invertible, then under the smoothing and approximation properties, `‖M^TG(ν, 0)‖ ≤ C_A η(ν)` at
every level, and for every `ζ > 0` there is `ν₀` with `‖M^TG(ν, 0)‖ ≤ ζ` for all `ν ≥ ν₀` and all
levels. -/
theorem norm_twoGridMatrix_le {η : ℕ → ℝ} {C_A : ℝ} (hunit : ∀ ℓ, IsUnit (H.A (ℓ + 1)))
    (hS : H.HasSmoothingProperty η) (hA : H.HasApproximationProperty C_A) :
    (∀ ν ℓ, ‖H.twoGridMatrix ν 0 ℓ‖ ≤ C_A * η ν) ∧
      ∀ ζ : ℝ, 0 < ζ → ∃ ν₀, ∀ ν ≥ ν₀, ∀ ℓ, ‖H.twoGridMatrix ν 0 ℓ‖ ≤ ζ := by
  have hbound : ∀ ν ℓ, ‖H.twoGridMatrix ν 0 ℓ‖ ≤ C_A * η ν := fun ν ℓ ↦
    norm_twoGridMatrix_zero_le (hunit ℓ) (hS.nonneg ν) (hS.norm_mul_smoother_pow_le ν ℓ)
      (hA.norm_mul_norm_le ℓ)
  refine ⟨hbound, fun ζ hζ ↦ ?_⟩
  have hlim : Tendsto (fun ν ↦ C_A * η ν) atTop (𝓝 0) := by
    simpa using hS.tendsto.const_mul C_A
  obtain ⟨ν₀, hν₀⟩ := eventually_atTop.1 (hlim.eventually (ge_mem_nhds hζ))
  exact ⟨ν₀, fun ν hν ℓ ↦ (hbound ν ℓ).trans (hν₀ ν hν)⟩

/-- **Richardson smoothing** (Hackbusch, Theorem 11.27). If every fine level matrix is positive
semidefinite and the smoother there is Richardson's iteration with damping `‖A_{ℓ+1}‖⁻¹`, the
smoothing property holds with Hackbusch's smoothing function `η₀`. -/
theorem hasSmoothingProperty_richardson (hA : ∀ ℓ, (H.A (ℓ + 1)).PosSemidef)
    (hN : ∀ ℓ, H.N (ℓ + 1) = (‖H.A (ℓ + 1)‖⁻¹ : ℝ) • 1) :
    H.HasSmoothingProperty richardsonEta where
  nonneg ν := (richardsonEta_pos ν).le
  tendsto := tendsto_richardsonEta
  norm_mul_smoother_pow_le ν ℓ := by
    set A := H.A (ℓ + 1)
    rcases eq_or_ne ‖A‖ 0 with h0 | h0
    · simp [norm_eq_zero.1 h0]
    -- With `X = ‖A‖⁻¹ A`, `0 ≤ X ≤ I`, `A = ‖A‖ X` and `S = I - X`.
    set X : Matrix _ _ 𝕜 := ‖A‖⁻¹ • A
    have hS : H.smoother (ℓ + 1) = 1 - X := by
      rw [smoother_def, hN, Matrix.smul_mul, Matrix.one_mul]
    have hAX : A = ‖A‖ • X := by rw [smul_inv_smul₀ h0]
    have hX0 : X.PosSemidef := (hA ℓ).smul (inv_nonneg.2 (norm_nonneg _))
    have hX1 : (1 - X).PosSemidef := by
      have hle : (‖A‖ • (1 : Matrix _ _ 𝕜) - A).PosSemidef :=
        ((hA ℓ).isHermitian.posSemidef_smul_one_sub_iff ‖A‖).2 fun i ↦
          (Real.le_norm_self _).trans ((hA ℓ).isHermitian.norm_eigenvalues₀_le_l2_opNorm i)
      have h1X : 1 - X = ‖A‖⁻¹ • (‖A‖ • (1 : Matrix _ _ 𝕜) - A) := by
        rw [smul_sub, inv_smul_smul₀ h0]
      rw [h1X]
      exact hle.smul (inv_nonneg.2 (norm_nonneg _))
    let : NormedAlgebra ℝ (Matrix (Fin (H.size (ℓ + 1))) (Fin (H.size (ℓ + 1))) 𝕜) :=
      Matrix.l2OpNormedAlgebraReal
    calc ‖A * H.smoother (ℓ + 1) ^ ν‖ = ‖A‖ * ‖X * (1 - X) ^ ν‖ := by
          rw [hS]
          nth_rw 1 [hAX]
          rw [Matrix.smul_mul, norm_smul, norm_norm]
      _ ≤ ‖A‖ * richardsonEta ν := by gcongr; exact hX0.norm_mul_one_sub_pow_le hX1 ν
      _ = richardsonEta ν * ‖A‖ := mul_comm _ _

end LevelHierarchy

end TauCeti
