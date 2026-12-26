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

In a Galerkin hierarchy, assume that the smoother powers for both pre- and post-smoothing
are energy-nonexpansive at every fine level. Richardson smoothing with `Λ ≥ ‖A‖` satisfies
this assumption.
For `ζ ≥ 0`, if `‖M^TG‖_{A_{ℓ+1}} ≤ ζ - ζ ^ γ` at every fine level, then `‖M_ℓ‖_{A_ℓ} ≤ ζ`
at every level for `ν₁` pre-smoothing steps, `ν₂` post-smoothing steps and `γ` coarse cycles.
When `ζ < 1`, this gives contraction and hence convergence, in particular for the W-cycle
`γ = 2` (Brenner–Scott, proof of Theorem 6.5.9).

The proof is an induction on the level through the identity
`M_{ℓ+1} = M^TG + S^ν₂ p M_ℓ^γ A_ℓ⁻¹ r A_{ℓ+1} S^ν₁`. In the Galerkin setting the prolongation
`p` is an isometry from the coarse to the fine energy norm, and `p A_ℓ⁻¹ r A_{ℓ+1}` is the energy-orthogonal
projection onto its range, so the energy norm of `p X A_ℓ⁻¹ r A_{ℓ+1}` is at most `‖X‖_{A_ℓ}` for
every coarse matrix `X`. Richardson's smoother `S = I - Λ⁻¹ A` with `Λ ≥ ‖A‖` is
energy-nonexpansive, so the perturbation term has energy norm at most `‖M_ℓ‖_{A_ℓ} ^ γ ≤ ζ ^ γ`.

## Main results

* `TauCeti.LevelHierarchy.energyOpNorm_multigridMatrix_le_of_twoGrid_of_smoother_pow_le_one`:
  the multigrid bound `‖M_ℓ‖_{A_ℓ} ≤ ζ` when both smoother powers are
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

/-- **Multigrid energy-norm bound from the two-grid bound** in a Galerkin hierarchy.
Assume that the powers of the smoother for `ν₁` pre-smoothing and `ν₂` post-smoothing steps
are energy-nonexpansive at every fine level. For `ζ ≥ 0`, if the two-grid matrix has energy
norm at most `ζ - ζ ^ γ` at every fine level, then the multigrid matrix with the same smoothing
steps and `γ` coarse cycles has energy norm at most `ζ` at every level. -/
theorem energyOpNorm_multigridMatrix_le_of_twoGrid_of_smoother_pow_le_one
    {ν₁ ν₂ γ : ℕ} {ζ : ℝ} (hζ : 0 ≤ ζ) (hG : ∀ ℓ, H.IsGalerkinLevel ℓ)
    (hS₁ : ∀ ℓ, energyOpNorm (H.A (ℓ + 1)) (H.smoother (ℓ + 1) ^ ν₁) ≤ 1)
    (hS₂ : ∀ ℓ, energyOpNorm (H.A (ℓ + 1)) (H.smoother (ℓ + 1) ^ ν₂) ≤ 1)
    (hTG : ∀ ℓ, energyOpNorm (H.A (ℓ + 1)) (H.twoGridMatrix ν₁ ν₂ ℓ) ≤ ζ - ζ ^ γ) (ℓ : ℕ) :
    energyOpNorm (H.A ℓ) (H.multigridMatrix ν₁ ν₂ γ ℓ) ≤ ζ := by
  induction ℓ with
  | zero => simpa using hζ
  | succ ℓ ih =>
    have hpd := (hG ℓ).posDef_fine
    let X := H.prol ℓ * H.multigridMatrix ν₁ ν₂ γ ℓ ^ γ * (H.A ℓ)⁻¹ * H.restr ℓ * H.A (ℓ + 1)
    have hX : energyOpNorm (H.A (ℓ + 1)) X ≤ ζ ^ γ :=
      ((hG ℓ).energyOpNorm_prol_mul_mul_inv_mul_restr_mul_le _).trans
        (((hG ℓ).posDef_coarse.energyOpNorm_pow_le _ γ).trans
          (pow_le_pow_left₀ (energyOpNorm_nonneg _ _) ih γ))
    have hcoarse : energyOpNorm (H.A (ℓ + 1))
        (H.smoother (ℓ + 1) ^ ν₂ * X * H.smoother (ℓ + 1) ^ ν₁) ≤ ζ ^ γ := by
      apply (hpd.energyOpNorm_mul_le _ _).trans
      apply (mul_le_of_le_one_right (energyOpNorm_nonneg _ _) (hS₁ ℓ)).trans
      apply (hpd.energyOpNorm_mul_le _ _).trans
      exact (mul_le_of_le_one_left (energyOpNorm_nonneg _ _) (hS₂ ℓ)).trans hX
    rw [multigridMatrix_succ_eq_twoGridMatrix_add]
    refine (hpd.energyOpNorm_add_le _ _).trans ?_
    refine (add_le_add (hTG ℓ) ?_).trans (sub_add_cancel _ _).le
    simp only [X, Matrix.mul_assoc] at hcoarse ⊢
    exact hcoarse

/-- **Multigrid energy-norm bound from the two-grid bound** with Richardson smoothing
`N_{ℓ+1} = Λ_{ℓ+1}⁻¹ I` and `‖A_{ℓ+1}‖ ≤ Λ_{ℓ+1}` at every fine level of a Galerkin hierarchy.
For `ζ ≥ 0`, if the two-grid matrix with `ν₁` pre-smoothing steps and `ν₂` post-smoothing steps
has energy norm at most `ζ - ζ ^ γ` at every fine level, then the multigrid matrix with the
same smoothing steps and `γ` coarse cycles has energy norm at most `ζ` at every level.
The case `ν₂ = 0` and `γ = 2` is the W-cycle bound of Brenner–Scott (proof of Theorem 6.5.9). -/
theorem energyOpNorm_multigridMatrix_le_of_twoGrid {Λ : ℕ → ℝ} {ν₁ ν₂ γ : ℕ} {ζ : ℝ}
    (hζ : 0 ≤ ζ) (hG : ∀ ℓ, H.IsGalerkinLevel ℓ)
    (hΛ : ∀ ℓ, ‖H.A (ℓ + 1)‖ ≤ Λ (ℓ + 1)) (hN : ∀ ℓ, H.N (ℓ + 1) = (Λ (ℓ + 1))⁻¹ • 1)
    (hTG : ∀ ℓ, energyOpNorm (H.A (ℓ + 1)) (H.twoGridMatrix ν₁ ν₂ ℓ) ≤ ζ - ζ ^ γ) :
    ∀ ℓ, energyOpNorm (H.A ℓ) (H.multigridMatrix ν₁ ν₂ γ ℓ) ≤ ζ :=
  energyOpNorm_multigridMatrix_le_of_twoGrid_of_smoother_pow_le_one hζ hG
    (fun ℓ ↦ energyOpNorm_smoother_pow_le_one_richardson (hG ℓ).posDef_fine (hΛ ℓ) (hN ℓ) ν₁)
    (fun ℓ ↦ energyOpNorm_smoother_pow_le_one_richardson (hG ℓ).posDef_fine (hΛ ℓ) (hN ℓ) ν₂) hTG

end TauCeti.LevelHierarchy
