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

For a function `g` holomorphic outside a closed disc about `0`, the `(-1)`-st circle Laurent
coefficient at a radius `R` is the residue at `0` of `w ↦ (w ^ 2)⁻¹ • g (w⁻¹)`. This is the
substitution `w = 1 / z` in the circle integral defining the coefficient, packaged as
`TauCeti.Contour.circleLaurentCoeff_neg_one_eq_residue`.
-/

public section

noncomputable section

open Complex Metric Set

open scoped Real

namespace TauCeti.Contour

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- On the punctured closed disc of radius `R⁻¹`, the function `w ↦ (w ^ 2)⁻¹ • g w⁻¹` is
holomorphic when `g` is holomorphic outside `‖z‖ = ρ` with `ρ < R`. -/
private lemma differentiableOn_inv_sq_smul_comp_inv {g : ℂ → E} {ρ R : ℝ} (hρ : 0 ≤ ρ)
    (hR : ρ < R) (hg : DifferentiableOn ℂ g {z : ℂ | ρ < ‖z‖}) :
    DifferentiableOn ℂ (fun w : ℂ => (w ^ 2)⁻¹ • g w⁻¹)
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
  have hsq : DifferentiableAt ℂ (fun z : ℂ => (z ^ 2)⁻¹) w :=
    (differentiableAt_id.pow 2).inv (pow_ne_zero 2 hwne)
  exact (hsq.smul hcomp).differentiableWithinAt

/-- **Inversion of the square-weighted circle integral.** Substituting `w = 1 / z` turns the
circle of radius `r` into the circle of radius `r⁻¹` without a sign:
`∮ w in C(0, r), (w ^ 2)⁻¹ • g w⁻¹ = ∮ z in C(0, r⁻¹), g z`. -/
private lemma circleIntegral_inv_sq_smul_comp_inv (g : ℂ → E) (r : ℝ) :
    (∮ w in C(0, r), (w ^ 2)⁻¹ • g w⁻¹) = ∮ z in C(0, r⁻¹), g z := by
  have hneg : (∮ w in C(0, r), -(w ^ 2)⁻¹ • g w⁻¹) =
      -(∮ w in C(0, r), (w ^ 2)⁻¹ • g w⁻¹) := by
    have hfun : (fun w : ℂ => -(w ^ 2)⁻¹ • g w⁻¹) =
        fun w : ℂ => (-1 : ℂ) • ((w ^ 2)⁻¹ • g w⁻¹) := by
      funext w
      rw [neg_smul, neg_one_smul]
    rw [hfun, circleIntegral.integral_smul]
    simp
  have hbase := circleIntegral_neg_inv_sq_smul_comp_inv g r
  rw [hneg] at hbase
  exact neg_inj.mp hbase

/-- **The `(-1)`-st Laurent coefficient as a residue.** If `g` is holomorphic outside the circle
of radius `ρ ≥ 0` around `0`, then for every radius `R > ρ` the `(-1)`-st circle Laurent
coefficient of `g` at radius `R` is the residue at `0` of `w ↦ (w ^ 2)⁻¹ • g (w⁻¹)`. This is the
substitution `w = 1 / z` in the circle integral defining the coefficient. -/
theorem circleLaurentCoeff_neg_one_eq_residue {g : ℂ → E} {ρ R : ℝ} (hρ : 0 ≤ ρ) (hR : ρ < R)
    (hg : DifferentiableOn ℂ g {z : ℂ | ρ < ‖z‖}) :
    circleLaurentCoeff g 0 R (-1) =
      residue (fun w : ℂ => (w ^ 2)⁻¹ • g w⁻¹) 0 := by
  have hRpos : 0 < R := lt_of_le_of_lt hρ hR
  have hrpos : 0 < R⁻¹ := inv_pos.mpr hRpos
  have hdiff := differentiableOn_inv_sq_smul_comp_inv hρ hR hg
  have hres := residue_eq_circleIntegral (f := fun w : ℂ => (w ^ 2)⁻¹ • g w⁻¹)
    (z₀ := 0) (r := R⁻¹) hrpos hdiff
  have hbase := circleIntegral_inv_sq_smul_comp_inv g R⁻¹
  rw [inv_inv] at hbase
  calc
    circleLaurentCoeff g 0 R (-1) = (2 * π * I : ℂ)⁻¹ • ∮ z in C(0, R), g z := by
      rw [circleLaurentCoeff_def]
      simp
    _ = (2 * π * I : ℂ)⁻¹ • ∮ w in C(0, R⁻¹), (w ^ 2)⁻¹ • g w⁻¹ := by rw [← hbase]
    _ = residue (fun w : ℂ => (w ^ 2)⁻¹ • g w⁻¹) 0 := hres.symm

end TauCeti.Contour

end

end
