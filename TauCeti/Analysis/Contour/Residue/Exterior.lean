/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Contour.Curve.Circle.Basic
public import TauCeti.Analysis.Contour.Residue.Basic

/-!
# Exterior Laurent coefficients as residues

For a function `g` holomorphic outside a closed disc about `0`, every circle Laurent coefficient at
a radius `R` is a residue at `0`: the `n`-th coefficient is the residue of
`w ↦ w ^ (n - 1) • g (w⁻¹)`. This is the substitution `w = 1 / z` in the circle integral defining
the coefficient, packaged as `TauCeti.Contour.circleLaurentCoeff_eq_residue`. The `(-1)`-st
coefficient, which is the residue of `w ↦ (w ^ 2)⁻¹ • g (w⁻¹)`, is the specialization
`TauCeti.Contour.circleLaurentCoeff_neg_one_eq_residue`.
-/

public section

noncomputable section

open Complex Metric Set

open scoped Real

namespace TauCeti.Contour

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- On the punctured closed disc of radius `R⁻¹`, the function `w ↦ w ^ m • g w⁻¹` is holomorphic
when `g` is holomorphic outside the closed disc of radius `ρ` about `0`, with `ρ < R`. -/
private lemma differentiableOn_inv_zpow_smul_comp_inv {g : ℂ → E} {ρ R : ℝ} (hρ : 0 ≤ ρ)
    (hR : ρ < R) (hg : DifferentiableOn ℂ g {z : ℂ | ρ < ‖z‖}) (m : ℤ) :
    DifferentiableOn ℂ (fun w : ℂ => w ^ m • g w⁻¹)
      (Metric.closedBall (0 : ℂ) R⁻¹ \ {0}) := by
  intro w hw
  have hwne : w ≠ 0 := hw.2
  have hwnorm : ‖w‖ ≤ R⁻¹ := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hw.1
  have hRpos : 0 < R := lt_of_le_of_lt hρ hR
  have hwinv : ρ < ‖w⁻¹‖ := by
    rw [norm_inv]
    have hle : R ≤ ‖w‖⁻¹ := by
      rw [← inv_inv R]
      exact (inv_le_inv₀ (inv_pos.mpr hRpos) (norm_pos_iff.mpr hwne)).mpr hwnorm
    exact lt_of_lt_of_le hR hle
  have hgat : DifferentiableAt ℂ g w⁻¹ :=
    hg.differentiableAt ((isOpen_lt continuous_const continuous_norm).mem_nhds hwinv)
  have hinvat : DifferentiableAt ℂ (fun z : ℂ => z⁻¹) w := differentiableAt_inv hwne
  have hcomp : DifferentiableAt ℂ (fun z : ℂ => g z⁻¹) w := hgat.comp w hinvat
  have hpow : DifferentiableAt ℂ (fun z : ℂ => z ^ m) w :=
    differentiableAt_zpow.mpr (Or.inl hwne)
  exact (hpow.smul hcomp).differentiableWithinAt

/-- **Every Laurent coefficient as a residue.** If `g` is holomorphic outside the closed disc of
radius `ρ ≥ 0` about `0`, then for every radius `R > ρ` and every degree `n : ℤ`, the `n`-th circle
Laurent coefficient of `g` at radius `R` is the residue at `0` of
`w ↦ w ^ (n - 1) • g (w⁻¹)`. This is the substitution `w = 1 / z` in the circle integral defining
the coefficient. -/
theorem circleLaurentCoeff_eq_residue {g : ℂ → E} {ρ R : ℝ} (hρ : 0 ≤ ρ) (hR : ρ < R)
    (hg : DifferentiableOn ℂ g {z : ℂ | ρ < ‖z‖}) (n : ℤ) :
    circleLaurentCoeff g 0 R n =
      residue (fun w : ℂ => w ^ (n - 1) • g w⁻¹) 0 := by
  have hRpos : 0 < R := lt_of_le_of_lt hρ hR
  have hrpos : 0 < R⁻¹ := inv_pos.mpr hRpos
  have hdiff := differentiableOn_inv_zpow_smul_comp_inv hρ hR hg (n - 1)
  have hres := residue_eq_circleIntegral (f := fun w : ℂ => w ^ (n - 1) • g w⁻¹)
    (z₀ := 0) (r := R⁻¹) hrpos hdiff
  have hbase := circleIntegral_inv_zpow_smul_comp_inv g R⁻¹ (n - 1)
  rw [inv_inv] at hbase
  calc
    circleLaurentCoeff g 0 R n = (2 * π * I : ℂ)⁻¹ • ∮ z in C(0, R), z ^ (-n - 1) • g z := by
      rw [circleLaurentCoeff_def]
      simp only [sub_zero]
    _ = (2 * π * I : ℂ)⁻¹ • ∮ w in C(0, R⁻¹), w ^ (n - 1) • g w⁻¹ := by
      congr 1
      rw [hbase]
      congr 1
      rw [show -(n - 1) - 2 = -n - 1 by ring]
    _ = residue (fun w : ℂ => w ^ (n - 1) • g w⁻¹) 0 := hres.symm

/-- **The `(-1)`-st Laurent coefficient as a residue.** If `g` is holomorphic outside the closed
disc of radius `ρ ≥ 0` about `0`, then for every radius `R > ρ` the `(-1)`-st circle Laurent
coefficient of `g` at radius `R` is the residue at `0` of `w ↦ (w ^ 2)⁻¹ • g (w⁻¹)`. This is the
degree `-1` specialization of `circleLaurentCoeff_eq_residue`. -/
theorem circleLaurentCoeff_neg_one_eq_residue {g : ℂ → E} {ρ R : ℝ} (hρ : 0 ≤ ρ) (hR : ρ < R)
    (hg : DifferentiableOn ℂ g {z : ℂ | ρ < ‖z‖}) :
    circleLaurentCoeff g 0 R (-1) =
      residue (fun w : ℂ => (w ^ 2)⁻¹ • g w⁻¹) 0 := by
  simpa using circleLaurentCoeff_eq_residue hρ hR hg (-1)

end TauCeti.Contour

end

end
