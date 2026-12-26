/-
Copyright (c) 2026 Bora Basa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bora Basa
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
import TauCeti.Analysis.Calculus.FDeriv.Prod

/-!
# Weighted gradient pairing on a product with the real line

On `E × ℝ` the product norm is the maximum norm. We pair the horizontal gradients and
the vertical derivatives separately and weight their sum by the power `|y| ^ γ`.
This is the integrand in the weak formulation of the Caffarelli–Silvestre extension.

When the test function is differentiable, its Fréchet derivative applied to the two
components of the other gradient gives the same pairing. Only the test function has
to be differentiable jointly in both coordinates.
-/

public section

noncomputable section

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Pair the horizontal and vertical derivatives with weight `|y| ^ γ`. At `y = 0`
the weight uses Lean's real power, so it is one for `γ = 0` and zero otherwise. -/
def weightedGradientPairing (γ : ℝ) (h φ : E × ℝ → ℝ) (p : E × ℝ) : ℝ :=
  |p.2| ^ γ *
    (inner ℝ (gradient (fun x ↦ h (x, p.2)) p.1) (gradient (fun x ↦ φ (x, p.2)) p.1) +
      deriv (fun y ↦ h (p.1, y)) p.2 * deriv (fun y ↦ φ (p.1, y)) p.2)

/-- Expand the weighted pairing into horizontal and vertical components. -/
theorem weightedGradientPairing_apply (γ : ℝ) (h φ : E × ℝ → ℝ) (p : E × ℝ) :
    weightedGradientPairing γ h φ p =
      |p.2| ^ γ *
        (inner ℝ (gradient (fun x ↦ h (x, p.2)) p.1) (gradient (fun x ↦ φ (x, p.2)) p.1) +
          deriv (fun y ↦ h (p.1, y)) p.2 * deriv (fun y ↦ φ (p.1, y)) p.2) := (rfl)

/-- Interchanging the two functions preserves their weighted pairing. -/
theorem weightedGradientPairing_comm (γ : ℝ) (h φ : E × ℝ → ℝ) :
    weightedGradientPairing γ h φ = weightedGradientPairing γ φ h := by
  funext p
  rw [weightedGradientPairing_apply, weightedGradientPairing_apply, real_inner_comm,
    mul_comm (deriv _ _)]

/-- Express the pairing using the derivative of the test function in the direction
given by the horizontal gradient and vertical derivative of `h`. -/
theorem weightedGradientPairing_eq_fderiv (γ : ℝ) (h : E × ℝ → ℝ)
    {φ : E × ℝ → ℝ} {p : E × ℝ} (hφ : DifferentiableAt ℝ φ p) :
    weightedGradientPairing γ h φ p =
      |p.2| ^ γ * fderiv ℝ φ p
        (gradient (fun x ↦ h (x, p.2)) p.1, deriv (fun y ↦ h (p.1, y)) p.2) := by
  rw [weightedGradientPairing_apply,
    fderiv_apply_eq_fderiv_slice_left_add_fderiv_slice_right hφ, inner_gradient_right,
    fderiv_eq_smul_deriv]
  simp only [starRingEnd_apply, star_trivial, smul_eq_mul]

end TauCeti
