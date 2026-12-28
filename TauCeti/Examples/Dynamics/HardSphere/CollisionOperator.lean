/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.CollisionOperator.Basic
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Measure.Lebesgue.HalfSpaceStrip
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.Chi.Moments
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Examples: the Boltzmann collision operator

Checks of the hard-sphere collision operator (`TauCeti.HardSphere.collisionOperator`).

* **Loss of the standard Gaussian density.** For the density `M` of the standard Gaussian law on
  `ℝ³`, the loss at `0` is `M(0) π √(8 / π)`.
* **The decay is needed.** In `ℝ²` the profile `g = 1_{‖v‖ ≥ 1}` satisfies
  `|g v| ≤ exp(−β ‖v‖² / 2)` with `β = 0`, and the gain at `v = 0` does not converge absolutely.
-/

public section

noncomputable section

open MeasureTheory Metric Set TauCeti.HardSphere
open scoped InnerProductSpace Real

namespace TauCeti.Examples.HardSphere

/-- **Check: the loss of the standard Gaussian density.** For
`M(v) = (2π)^(−3/2) exp(−‖v‖² / 2)` on `ℝ³`, the loss at `0` is `M(0) π √(8 / π)`. -/
theorem collisionLoss_standardGaussian :
    collisionLoss (fun v : EuclideanSpace ℝ (Fin 3) ↦
      (2 * π) ^ (-(3 / 2) : ℝ) * Real.exp (-(1 / 2) * ‖v‖ ^ 2)) 0 =
        (2 * π) ^ (-(3 / 2) : ℝ) * π * √(8 / π) := by
  have hball : (volume : Measure (EuclideanSpace ℝ (Fin (3 - 1)))).real (ball 0 1) = π := by
    simpa using TauCeti.volume_real_ball_of_finrank_eq_two (V := EuclideanSpace ℝ (Fin (3 - 1)))
      (by simp) 0 zero_le_one
  -- The integral is the mean norm of the standard Gaussian law.
  have hint : ∫ w : EuclideanSpace ℝ (Fin 3),
      ‖w‖ * ((2 * π) ^ (-(3 / 2) : ℝ) * Real.exp (-(1 / 2) * ‖w‖ ^ 2)) = √(8 / π) := by
    have h := Probability.integral_norm_stdGaussian (EuclideanSpace ℝ (Fin 3))
    rw [Probability.stdGaussian_eq_withDensity_norm,
      MeasureTheory.integral_withDensity_ofReal (by fun_prop) (.of_forall fun _ ↦ by positivity),
      finrank_euclideanSpace_fin, Probability.integral_id_chiMeasure (by positivity) one_pos] at h
    have hΓ : Real.Gamma ((3 : ℕ) / 2) = √π / 2 := by
      rw [show ((3 : ℕ) / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
        Real.Gamma_one_half_eq]
      ring
    have hΓ' : Real.Gamma (((3 : ℕ) + 1) / 2) = 1 := by
      rw [show (((3 : ℕ) + 1) / 2 : ℝ) = 2 by norm_num, Real.Gamma_two]
    rw [hΓ, hΓ'] at h
    calc _ = _ := integral_congr_ae (.of_forall fun w ↦ by
          simp only [smul_eq_mul]
          rw [mul_comm]
          congr 3 <;> push_cast <;> ring)
      _ = _ := h
      _ = √(8 / π) := by
        rw [show (8 / π : ℝ) = 2 ^ 2 * 2 / π by norm_num, Real.sqrt_div (by positivity),
          Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
        field_simp
  rw [collisionLoss_euclideanSpace, hball]
  simp only [sub_zero, hint, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, Real.exp_zero, mul_one, mul_assoc]

/-- **Check: the decay of the profile is needed.** The profile `g = 1_{‖v‖ ≥ 1}` in the plane is
bounded by `1`, and the integrand of the gain at `v = 0` is not integrable. -/
theorem not_integrable_gain_indicator :
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := {v | 1 ≤ ‖v‖}.indicator 1
    ¬ Integrable (fun p : EuclideanSpace ℝ (Fin 2) × sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
      collisionKernel ((0, p.1), p.2) *
        (g (scatter (p.2 : EuclideanSpace ℝ (Fin 2)) (0, p.1)).1 *
          g (scatter (p.2 : EuclideanSpace ℝ (Fin 2)) (0, p.1)).2))
      (volume.prod (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere) := by
  intro g h
  have hne : (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere ≠ 0 :=
    fun h0 ↦ (Measure.toSphere_real_univ_pos
      (volume : Measure (EuclideanSpace ℝ (Fin 2)))).ne' (by simp [h0])
  have : (ae (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere).NeBot := ae_neBot.2 hne
  obtain ⟨ω, hω⟩ := h.prod_left_ae.exists
  have hω₁ : ‖(ω : EuclideanSpace ℝ (Fin 2))‖ = 1 := norm_eq_of_mem_sphere ω
  refine (measure_mono ?_).trans_lt (hω.measure_norm_ge_lt_top one_pos) |>.ne
    (addHaar_setOf_le_inner_and_le_norm_sub_eq_top volume (by simp) hω₁ 1 1)
  rintro w ⟨h₁, h₂⟩
  have hw : scatter (ω : EuclideanSpace ℝ (Fin 2)) (0, w) =
      (⟪w, (ω : EuclideanSpace ℝ (Fin 2))⟫_ℝ • (ω : EuclideanSpace ℝ (Fin 2)),
        w - ⟪w, (ω : EuclideanSpace ℝ (Fin 2))⟫_ℝ • (ω : EuclideanSpace ℝ (Fin 2))) := by
    simp [scatter_apply, sub_eq_add_neg]
  have h₃ : 1 ≤ ‖⟪w, (ω : EuclideanSpace ℝ (Fin 2))⟫_ℝ • (ω : EuclideanSpace ℝ (Fin 2))‖ := by
    rw [norm_smul, hω₁, mul_one]
    exact h₁.trans (le_abs_self _)
  simp only [hw, g, collisionKernel_def, sub_zero, mem_ofPred_eq,
    indicator_of_mem (s := {v : EuclideanSpace ℝ (Fin 2) | 1 ≤ ‖v‖}) h₃,
    indicator_of_mem (s := {v : EuclideanSpace ℝ (Fin 2) | 1 ≤ ‖v‖}) h₂, Pi.one_apply, mul_one]
  exact (h₁.trans (le_max_left _ _)).trans (le_abs_self _)

end TauCeti.Examples.HardSphere
