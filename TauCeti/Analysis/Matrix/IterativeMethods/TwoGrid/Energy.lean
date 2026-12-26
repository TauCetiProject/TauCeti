/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.EnergyNorm
public import TauCeti.Analysis.Matrix.IterativeMethods.Galerkin
public import TauCeti.Analysis.Matrix.IterativeMethods.Richardson
import TauCeti.Algebra.Ring.Commute
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Energy estimates for a Galerkin two-grid step

Prolongation preserves the energy norm and the coarse solve of the restricted fine residual
is nonexpansive. The latter follows from positivity of the fine matrix times the coarse
correction. Richardson smoothing with a spectral upper bound is also energy-nonexpansive.

## Main results

* `TauCeti.LevelHierarchy.IsGalerkinLevel.energyNorm_prol_mulVec`: prolongation is an isometry
  from the coarse to the fine energy norm.
* `TauCeti.LevelHierarchy.IsGalerkinLevel.energyNorm_inv_mulVec_restr_mulVec_le`: the coarse
  solve of the restricted fine residual `A_ℓ⁻¹ r A_{ℓ+1} v` has coarse energy norm at most the
  fine energy norm of `v`.
* `TauCeti.LevelHierarchy.IsGalerkinLevel.energyOpNorm_prol_mul_mul_inv_mul_restr_mul_le`:
  `‖p X A_ℓ⁻¹ r A_{ℓ+1}‖_{A_{ℓ+1}} ≤ ‖X‖_{A_ℓ}`.
* `TauCeti.LevelHierarchy.energyOpNorm_smoother_pow_le_one_richardson`: Richardson's smoother
  `S = I - Λ⁻¹ A` with `Λ ≥ ‖A‖` and positive definite `A` satisfies `‖S ^ m‖_A ≤ 1`.

## References

* Susanne C. Brenner, L. Ridgway Scott, *The Mathematical Theory of Finite Element Methods*,
  third edition, Texts in Applied Mathematics 15, Springer, 2008, the smoother (6.3.2), p. 160.
* Wolfgang Hackbusch, *Iterative Solution of Large Sparse Systems of Equations*, second edition,
  Applied Mathematical Sciences 95, Springer, 2016, (11.75a,b), p. 304, for the Galerkin setting.
-/

public section

open scoped Matrix.Norms.L2Operator ComplexOrder

namespace TauCeti.LevelHierarchy

open Matrix

variable {𝕜 : Type*} [RCLike 𝕜] {H : LevelHierarchy 𝕜}

/-- At a Galerkin level, prolongation is an isometry from the coarse to the fine energy norm:
`‖p w‖_{A_{ℓ+1}} = ‖w‖_{A_ℓ}`. -/
@[simp]
theorem IsGalerkinLevel.energyNorm_prol_mulVec {ℓ : ℕ} (hG : H.IsGalerkinLevel ℓ)
    (w : Fin (H.size ℓ) → 𝕜) :
    energyNorm (H.A (ℓ + 1)) (H.prol ℓ *ᵥ w) = energyNorm (H.A ℓ) w := by
  have h := energyNorm_mul_mul_conjTranspose (H.prol ℓ)ᴴ (H.A (ℓ + 1)) w
  rw [conjTranspose_conjTranspose, ← hG.restr_eq, ← hG.coarse_eq] at h
  exact h.symm

/-- At a Galerkin level, the coarse solve `A_ℓ⁻¹ r A_{ℓ+1} v` of the restricted fine residual has
coarse energy norm at most the fine energy norm of `v`: its prolongation is the
energy-orthogonal projection of `v` onto the range of `p`. -/
theorem IsGalerkinLevel.energyNorm_inv_mulVec_restr_mulVec_le {ℓ : ℕ}
    (hG : H.IsGalerkinLevel ℓ) (v : Fin (H.size (ℓ + 1)) → 𝕜) :
    energyNorm (H.A ℓ) ((H.A ℓ)⁻¹ *ᵥ (H.restr ℓ *ᵥ (H.A (ℓ + 1) *ᵥ v))) ≤
      energyNorm (H.A (ℓ + 1)) v := by
  have h := hG.posSemidef_mul_coarseCorrection
  rw [hG.mul_coarseCorrection_eq_sub] at h
  have hle := h.re_dotProduct_nonneg v
  rw [sub_mulVec, dotProduct_sub, map_sub, sub_nonneg] at hle
  have he := energyNorm_mul_mul_conjTranspose
    ((H.A ℓ)⁻¹ * H.restr ℓ * H.A (ℓ + 1))ᴴ (H.A ℓ) v
  rw [conjTranspose_conjTranspose, ← mulVec_mulVec, ← mulVec_mulVec] at he
  rw [← he, energyNorm_def, energyNorm_def]
  exact Real.sqrt_le_sqrt hle

/-- At a Galerkin level, for every coarse matrix `X`, the energy norm of `p X A_ℓ⁻¹ r A_{ℓ+1}` at
the fine level is at most the energy norm of `X` at the coarse level. -/
theorem IsGalerkinLevel.energyOpNorm_prol_mul_mul_inv_mul_restr_mul_le {ℓ : ℕ}
    (hG : H.IsGalerkinLevel ℓ) (X : Matrix (Fin (H.size ℓ)) (Fin (H.size ℓ)) 𝕜) :
    energyOpNorm (H.A (ℓ + 1)) (H.prol ℓ * X * (H.A ℓ)⁻¹ * H.restr ℓ * H.A (ℓ + 1)) ≤
      energyOpNorm (H.A ℓ) X := by
  refine energyOpNorm_le (energyOpNorm_nonneg _ _) fun v ↦ ?_
  simp only [← mulVec_mulVec, hG.energyNorm_prol_mulVec]
  exact (hG.posDef_coarse.energyNorm_mulVec_le X _).trans (mul_le_mul_of_nonneg_left
    (hG.energyNorm_inv_mulVec_restr_mulVec_le v) (energyOpNorm_nonneg _ _))

/-- Richardson's smoother is energy-nonexpansive: if `A_ℓ` is positive definite,
`‖A_ℓ‖ ≤ Λ` and `N_ℓ = Λ⁻¹ I`, then every power of the smoothing iteration matrix
`S_ℓ = I - Λ⁻¹ A_ℓ` has energy norm at most `1`. -/
theorem energyOpNorm_smoother_pow_le_one_richardson {ℓ : ℕ} {Λ : ℝ} (hA : (H.A ℓ).PosDef)
    (hΛ : ‖H.A ℓ‖ ≤ Λ) (hN : H.N ℓ = Λ⁻¹ • 1) (m : ℕ) :
    energyOpNorm (H.A ℓ) (H.smoother ℓ ^ m) ≤ 1 := by
  obtain ⟨hY, hS0⟩ := hA.posSemidef.posSemidef_inv_smul_and_one_sub hΛ
  have hS1 : ‖1 - Λ⁻¹ • H.A ℓ‖ ≤ 1 :=
    (hS0.l2_opNorm_le_iff zero_le_one).2 (by simpa only [one_smul, sub_sub_cancel] using hY)
  rw [H.smoother_eq_one_sub_smul hN,
    hA.energyOpNorm_eq_l2_opNorm_of_commute (((Commute.refl _).one_sub_smul_right _).pow_right m)]
  exact (l2_opNorm_pow_le _ m).trans (pow_le_one₀ (norm_nonneg _) hS1)

end TauCeti.LevelHierarchy
