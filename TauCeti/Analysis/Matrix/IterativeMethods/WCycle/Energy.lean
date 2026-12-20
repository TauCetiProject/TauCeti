/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.EnergyNorm
public import TauCeti.Analysis.Matrix.IterativeMethods.Galerkin
public import TauCeti.Analysis.Matrix.IterativeMethods.Multigrid
import TauCeti.Algebra.Ring.Commute
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Multigrid convergence in the energy norm from the two-grid bound

In the Galerkin setting at every level of a multigrid hierarchy, the energy norm of the
multigrid iteration matrix with `m` pre-smoothing steps, no post-smoothing and `γ` coarse cycles
is controlled level by level by that of the two-grid matrix (Brenner–Scott, proof of
Theorem 6.5.9): if `‖M^TG‖_{A_{ℓ+1}} ≤ ζ - ζ ^ γ` at every fine level and `ζ ≥ 0`, then
`‖M_ℓ‖_{A_ℓ} ≤ ζ` at every level. For `γ = 2` this is the energy-norm convergence of the W-cycle.

The proof is an induction on the level through the identity
`M_{ℓ+1} = M^TG + p M_ℓ^γ A_ℓ⁻¹ r A_{ℓ+1} S^m`. In the Galerkin setting the prolongation `p` is an
isometry from the coarse to the fine energy norm, and `p A_ℓ⁻¹ r A_{ℓ+1}` is the energy-orthogonal
projection onto its range, so the energy norm of `p X A_ℓ⁻¹ r A_{ℓ+1}` is at most `‖X‖_{A_ℓ}` for
every coarse matrix `X`. Richardson's smoother `S = I - Λ⁻¹ A` with `Λ ≥ ‖A‖` is
energy-nonexpansive, so the perturbation term has energy norm at most `‖M_ℓ‖_{A_ℓ} ^ γ ≤ ζ ^ γ`.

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
* `TauCeti.LevelHierarchy.energyOpNorm_multigridMatrix_le_of_twoGrid_of_smoother_pow_le_one`:
  the multigrid bound `‖M_ℓ‖_{A_ℓ} ≤ ζ` for smoothers whose `m`-th powers are
  energy-nonexpansive.
* `TauCeti.LevelHierarchy.energyOpNorm_multigridMatrix_le_of_twoGrid`: **multigrid convergence
  from the two-grid bound** with Richardson smoothing.

## References

* Susanne C. Brenner, L. Ridgway Scott, *The Mathematical Theory of Finite Element Methods*,
  third edition, Texts in Applied Mathematics 15, Springer, 2008, the proof of Theorem 6.5.9,
  p. 165, for `γ = 2`, with the smoother (6.3.2), p. 160.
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
theorem IsGalerkinLevel.energyNorm_prol_mulVec {ℓ : ℕ} (hG : H.IsGalerkinLevel ℓ)
    (w : Fin (H.size ℓ) → 𝕜) :
    energyNorm (H.A (ℓ + 1)) (H.prol ℓ *ᵥ w) = energyNorm (H.A ℓ) w := by
  rw [energyNorm_def, energyNorm_def, hG.coarse_eq, hG.restr_eq, star_mulVec,
    ← dotProduct_mulVec]
  simp only [mulVec_mulVec, Matrix.mul_assoc]

/-- At a Galerkin level, the coarse solve `A_ℓ⁻¹ r A_{ℓ+1} v` of the restricted fine residual has
coarse energy norm at most the fine energy norm of `v`: its prolongation is the
energy-orthogonal projection of `v` onto the range of `p`. -/
theorem IsGalerkinLevel.energyNorm_inv_mulVec_restr_mulVec_le {ℓ : ℕ}
    (hG : H.IsGalerkinLevel ℓ) (v : Fin (H.size (ℓ + 1)) → 𝕜) :
    energyNorm (H.A ℓ) ((H.A ℓ)⁻¹ *ᵥ (H.restr ℓ *ᵥ (H.A (ℓ + 1) *ᵥ v))) ≤
      energyNorm (H.A (ℓ + 1)) v := by
  set w := (H.A ℓ)⁻¹ *ᵥ (H.restr ℓ *ᵥ (H.A (ℓ + 1) *ᵥ v))
  have hAw : H.A ℓ *ᵥ w = H.restr ℓ *ᵥ (H.A (ℓ + 1) *ᵥ v) := by
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hG.isUnit_coarse),
      one_mulVec]
  -- The fine residual of `p w` restricts to zero, so `p w` is energy-orthogonal to `v - p w`.
  have hres : H.restr ℓ *ᵥ (H.A (ℓ + 1) *ᵥ (v - H.prol ℓ *ᵥ w)) = 0 := by
    rw [mulVec_sub, mulVec_sub, ← hAw, hG.coarse_eq]
    simp only [mulVec_mulVec, Matrix.mul_assoc, sub_self]
  have h := hG.posDef_fine.posSemidef.energyNorm_add_sq (H.prol ℓ *ᵥ w) (v - H.prol ℓ *ᵥ w)
  simp only [add_sub_cancel, star_mulVec, ← dotProduct_mulVec, ← hG.restr_eq, hres,
    dotProduct_zero, map_zero, mul_zero, add_zero, hG.energyNorm_prol_mulVec] at h
  refine (sq_le_sq₀ (energyNorm_nonneg _ _) (energyNorm_nonneg _ _)).1 ?_
  rw [h]
  exact le_add_of_nonneg_right (sq_nonneg _)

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
  have hΛ0 : 0 ≤ Λ := (norm_nonneg _).trans hΛ
  -- `Y = Λ⁻¹ A` satisfies `0 ≤ Y ≤ 1`, hence so does `S = 1 - Y`, so `‖S‖ ≤ 1`.
  have hY : (Λ⁻¹ • H.A ℓ).PosSemidef := hA.posSemidef.smul (inv_nonneg.2 hΛ0)
  have hYn : ‖Λ⁻¹ • H.A ℓ‖ ≤ 1 := by
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), norm_smul, RCLike.norm_ofReal,
      abs_of_nonneg (inv_nonneg.2 hΛ0)]
    exact inv_mul_le_one_of_le₀ hΛ hΛ0
  have hS0 : (1 - Λ⁻¹ • H.A ℓ).PosSemidef := by
    simpa only [one_smul] using (hY.l2_opNorm_le_iff zero_le_one).1 hYn
  have hS1 : ‖1 - Λ⁻¹ • H.A ℓ‖ ≤ 1 :=
    (hS0.l2_opNorm_le_iff zero_le_one).2 (by simpa only [one_smul, sub_sub_cancel] using hY)
  rw [H.smoother_eq_one_sub_smul hN,
    hA.energyOpNorm_eq_l2_opNorm_of_commute (((Commute.refl _).one_sub_smul_right _).pow_right m)]
  exact (l2_opNorm_pow_le _ m).trans (pow_le_one₀ (norm_nonneg _) hS1)

/-- **Multigrid convergence in the energy norm from the two-grid bound**, for any smoother whose
`m`-th power is energy-nonexpansive. In the Galerkin setting at every level, let `ζ ≥ 0` and let
`‖S_{ℓ+1}^m‖_{A_{ℓ+1}} ≤ 1` at every fine level. If the two-grid matrix with `m` pre-smoothing
steps and no post-smoothing has energy norm at most `ζ - ζ ^ γ` at every fine level, then the
multigrid matrix with `m` pre-smoothing steps, no post-smoothing and `γ` coarse cycles has energy
norm at most `ζ` at every level. -/
theorem energyOpNorm_multigridMatrix_le_of_twoGrid_of_smoother_pow_le_one
    {m γ : ℕ} {ζ : ℝ} (hζ : 0 ≤ ζ) (hG : ∀ ℓ, H.IsGalerkinLevel ℓ)
    (hS : ∀ ℓ, energyOpNorm (H.A (ℓ + 1)) (H.smoother (ℓ + 1) ^ m) ≤ 1)
    (hTG : ∀ ℓ, energyOpNorm (H.A (ℓ + 1)) (H.twoGridMatrix m 0 ℓ) ≤ ζ - ζ ^ γ) (ℓ : ℕ) :
    energyOpNorm (H.A ℓ) (H.multigridMatrix m 0 γ ℓ) ≤ ζ := by
  induction ℓ with
  | zero => simpa using hζ
  | succ ℓ ih =>
    have hpd := (hG ℓ).posDef_fine
    -- The perturbation `p M_ℓ^γ A_ℓ⁻¹ r A_{ℓ+1} S^m` has energy norm at most `ζ ^ γ`.
    have hcoarse : energyOpNorm (H.A (ℓ + 1))
        (H.prol ℓ * H.multigridMatrix m 0 γ ℓ ^ γ * (H.A ℓ)⁻¹ * H.restr ℓ * H.A (ℓ + 1) *
          H.smoother (ℓ + 1) ^ m) ≤ ζ ^ γ :=
      calc _ ≤ energyOpNorm (H.A ℓ) (H.multigridMatrix m 0 γ ℓ ^ γ) *
              energyOpNorm (H.A (ℓ + 1)) (H.smoother (ℓ + 1) ^ m) :=
            (hpd.energyOpNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
              ((hG ℓ).energyOpNorm_prol_mul_mul_inv_mul_restr_mul_le _) (energyOpNorm_nonneg _ _))
        _ ≤ energyOpNorm (H.A ℓ) (H.multigridMatrix m 0 γ ℓ) ^ γ :=
            (mul_le_of_le_one_right (energyOpNorm_nonneg _ _) (hS ℓ)).trans
              ((hG ℓ).posDef_coarse.energyOpNorm_pow_le _ γ)
        _ ≤ ζ ^ γ := pow_le_pow_left₀ (energyOpNorm_nonneg _ _) ih γ
    rw [multigridMatrix_succ_eq_twoGridMatrix_add, pow_zero, Matrix.one_mul]
    linarith [hpd.energyOpNorm_add_le (H.twoGridMatrix m 0 ℓ)
      (H.prol ℓ * H.multigridMatrix m 0 γ ℓ ^ γ * (H.A ℓ)⁻¹ * H.restr ℓ * H.A (ℓ + 1) *
        H.smoother (ℓ + 1) ^ m), hTG ℓ]

/-- **Multigrid convergence in the energy norm from the two-grid bound** (Brenner–Scott, proof
of Theorem 6.5.9, for `γ = 2`). In the Galerkin setting at every level, with Richardson
smoothing `N_{ℓ+1} = Λ_{ℓ+1}⁻¹ I` and `‖A_{ℓ+1}‖ ≤ Λ_{ℓ+1}` at every fine level, let `ζ ≥ 0`. If the
two-grid matrix with `m` pre-smoothing steps and no post-smoothing has energy norm at most
`ζ - ζ ^ γ` at every fine level, then the multigrid matrix with `m` pre-smoothing steps, no
post-smoothing and `γ` coarse cycles has energy norm at most `ζ` at every level. No lower bound
on `γ` is needed. -/
theorem energyOpNorm_multigridMatrix_le_of_twoGrid {Λ : ℕ → ℝ} {m γ : ℕ} {ζ : ℝ}
    (hζ : 0 ≤ ζ) (hG : ∀ ℓ, H.IsGalerkinLevel ℓ)
    (hΛ : ∀ ℓ, ‖H.A (ℓ + 1)‖ ≤ Λ (ℓ + 1)) (hN : ∀ ℓ, H.N (ℓ + 1) = (Λ (ℓ + 1))⁻¹ • 1)
    (hTG : ∀ ℓ, energyOpNorm (H.A (ℓ + 1)) (H.twoGridMatrix m 0 ℓ) ≤ ζ - ζ ^ γ) :
    ∀ ℓ, energyOpNorm (H.A ℓ) (H.multigridMatrix m 0 γ ℓ) ≤ ζ :=
  energyOpNorm_multigridMatrix_le_of_twoGrid_of_smoother_pow_le_one hζ hG
    (fun ℓ ↦ energyOpNorm_smoother_pow_le_one_richardson (hG ℓ).posDef_fine (hΛ ℓ) (hN ℓ) m) hTG

end TauCeti.LevelHierarchy
