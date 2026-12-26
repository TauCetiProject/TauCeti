/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IterativeMethods.Multigrid
public import TauCeti.Analysis.Matrix.IterativeMethods.TwoGrid.Energy

/-!
# Multigrid energy-norm bound from the two-grid bound

In a Galerkin hierarchy, assume that the `m`-th power of the smoother is energy-nonexpansive
at every fine level. Richardson smoothing with `Λ ≥ ‖A‖` satisfies this assumption.
For `ζ ≥ 0`, if `‖M^TG‖_{A_{ℓ+1}} ≤ ζ - ζ ^ γ` at every fine level, then `‖M_ℓ‖_{A_ℓ} ≤ ζ`
at every level for `m` pre-smoothing steps, no post-smoothing and `γ` coarse cycles.
When `ζ < 1`, this gives contraction and hence convergence, in particular for the W-cycle
`γ = 2` (Brenner–Scott, proof of Theorem 6.5.9).

The proof is an induction on the level through the identity
`M_{ℓ+1} = M^TG + p M_ℓ^γ A_ℓ⁻¹ r A_{ℓ+1} S^m`. In the Galerkin setting the prolongation `p` is an
isometry from the coarse to the fine energy norm, and `p A_ℓ⁻¹ r A_{ℓ+1}` is the energy-orthogonal
projection onto its range, so the energy norm of `p X A_ℓ⁻¹ r A_{ℓ+1}` is at most `‖X‖_{A_ℓ}` for
every coarse matrix `X`. Richardson's smoother `S = I - Λ⁻¹ A` with `Λ ≥ ‖A‖` is
energy-nonexpansive, so the perturbation term has energy norm at most `‖M_ℓ‖_{A_ℓ} ^ γ ≤ ζ ^ γ`.

## Main results

* `TauCeti.LevelHierarchy.energyOpNorm_multigridMatrix_le_of_twoGrid_of_smoother_pow_le_one`:
  the multigrid bound `‖M_ℓ‖_{A_ℓ} ≤ ζ` for smoothers whose `m`-th powers are
  energy-nonexpansive.
* `TauCeti.LevelHierarchy.energyOpNorm_multigridMatrix_le_of_twoGrid`: the multigrid energy-norm
  bound from the two-grid bound with Richardson smoothing.

## References

* Susanne C. Brenner, L. Ridgway Scott, *The Mathematical Theory of Finite Element Methods*,
  third edition, Texts in Applied Mathematics 15, Springer, 2008, the proof of Theorem 6.5.9,
  p. 165, for `γ = 2`, with the smoother (6.3.2), p. 160.
-/

public section

open scoped Matrix.Norms.L2Operator ComplexOrder

namespace TauCeti.LevelHierarchy

open Matrix

variable {𝕜 : Type*} [RCLike 𝕜] {H : LevelHierarchy 𝕜}

/-- **Multigrid energy-norm bound from the two-grid bound**, for any smoother whose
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

/-- **Multigrid energy-norm bound from the two-grid bound** (Brenner–Scott, proof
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
