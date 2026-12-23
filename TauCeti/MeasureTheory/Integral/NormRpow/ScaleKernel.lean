/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.NormRpow
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Scale-`r` Poisson-type kernel bounds

Let `E` be a finite-dimensional real normed space with an additive Haar measure `mu`.  This file
proves integrability and uniform integral bounds for the scale-`r` Poisson-type kernel
`y ↦ r ^ δ / (r + ‖x - y‖) ^ (dim E + δ)` for `0 < δ` and `0 ≤ r`.

## Main declarations

* `TauCeti.integrable_rpow_div_add_norm_sub_rpow`, `TauCeti.integral_rpow_div_add_norm_sub_rpow_le`,
  and `TauCeti.lintegral_rpow_div_add_norm_sub_rpow_le`: integrability and uniform
  `μ.real (ball 0 1) * (1 + dim E / δ)` integral and lower-integral bounds for the scale-`r`
  Poisson-type kernel `y ↦ r ^ δ / (r + ‖x - y‖) ^ (dim E + δ)` for `0 < δ` and `0 ≤ r`.

## Scale-`r` kernel bounds

The kernel `y ↦ r ^ δ / (r + ‖x - y‖) ^ (dim E + δ)` is split at the sphere `‖x - y‖ = r`:
inside it is at most `r ^ (-dim E)`, outside at most `r ^ δ * ‖x - y‖ ^ (-(dim E + δ))`, and
the exterior-ball formula gives the bound `mu.real (ball 0 1) * (1 + dim E / δ)`, uniform in
`r` and `x`; this is the Schur-test row/column bound of the `T(1)` theorem.

## References

* G. David and J.-L. Journé, *A boundedness criterion for generalized Calderón–Zygmund
  operators*, Ann. of Math. 120 (1984), 371–397.
* E. M. Stein, *Harmonic Analysis*, Princeton University Press, 1993, Ch. VII, §3.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Metric Set
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {mu : Measure E} [mu.IsAddHaarMeasure]

private theorem ae_rpow_div_add_norm_sub_rpow_le {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r) (x : E) :
    ∀ᵐ y ∂mu,
      r ^ δ / (r + ‖x - y‖) ^ ((Module.finrank ℝ E : ℝ) + δ) ≤
        (ball x r).indicator (fun _ ↦ r ^ (-(Module.finrank ℝ E : ℝ))) y +
          (closedBall x r)ᶜ.indicator
            (fun y ↦ r ^ δ * ‖x - y‖ ^ (-((Module.finrank ℝ E : ℝ) + δ))) y := by
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  have hsphere : mu (sphere x r) = 0 := Measure.addHaar_sphere_of_ne_zero mu x hr.ne'
  filter_upwards [compl_mem_ae_iff.2 hsphere] with y hy
  by_cases hball : y ∈ ball x r
  -- Inside the ball: bound the kernel by the constant `r ^ (-n)`.
  · have hpow : r ^ (n + δ) ≤ (r + ‖x - y‖) ^ (n + δ) :=
      Real.rpow_le_rpow hr.le (le_add_of_nonneg_right (norm_nonneg _)) (by positivity)
    have h1 : r ^ δ / (r + ‖x - y‖) ^ (n + δ) ≤ r ^ (-n) :=
      (div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hr _) hpow).trans_eq <| by
        rw [div_eq_iff (Real.rpow_pos_of_pos hr _).ne', ← Real.rpow_add hr]; congr 1; ring
    rw [Set.indicator_of_mem hball]
    exact le_add_of_le_of_nonneg h1 (Set.indicator_nonneg (fun _ _ ↦ by positivity) y)
  -- Outside the ball: bound the kernel by `r ^ δ * ‖x - y‖ ^ (-(n + δ))`.
  · have hle : r ≤ ‖x - y‖ := by
      simpa [mem_ball, dist_eq_norm, norm_sub_rev] using hball
    have hcomp : y ∈ (closedBall x r)ᶜ := fun hcb ↦
      hy (mem_sphere.2 (le_antisymm hcb (by rwa [dist_eq_norm, norm_sub_rev])))
    have hnorm_pos : 0 < ‖x - y‖ := hr.trans_le hle
    have hpow : ‖x - y‖ ^ (n + δ) ≤ (r + ‖x - y‖) ^ (n + δ) :=
      Real.rpow_le_rpow hnorm_pos.le (le_add_of_nonneg_left hr.le) (by positivity)
    have h2 : r ^ δ / (r + ‖x - y‖) ^ (n + δ) ≤ r ^ δ * ‖x - y‖ ^ (-(n + δ)) :=
      (div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hnorm_pos _) hpow).trans_eq
        (by rw [div_eq_mul_inv, Real.rpow_neg (norm_nonneg _)])
    rw [Set.indicator_of_mem hcomp]
    exact le_add_of_nonneg_of_le (Set.indicator_nonneg (fun _ _ ↦ by positivity) y) h2

private theorem integrable_rpow_div_add_norm_sub_rpow_majorants {δ r : ℝ} (hδ : 0 < δ)
    (hr : 0 < r) (x : E) :
    Integrable ((ball x r).indicator fun _ : E ↦ r ^ (-(Module.finrank ℝ E : ℝ))) mu ∧
      Integrable ((closedBall x r)ᶜ.indicator
        fun y : E ↦ r ^ δ * ‖x - y‖ ^ (-((Module.finrank ℝ E : ℝ) + δ))) mu := by
  refine ⟨?_, ?_⟩
  · rw [integrable_indicator_iff measurableSet_ball]
    exact integrableOn_const (hs := measure_ball_lt_top.ne)
  · rw [integrable_indicator_iff isClosed_closedBall.measurableSet.compl]
    exact (integrableOn_norm_sub_rpow_compl_closedBall (mu := mu) (by linarith) hr x).const_mul _

/-- The scale-`r` Poisson-type kernel `y ↦ r ^ δ / (r + ‖x - y‖) ^ (dim E + δ)` is integrable
with respect to any additive Haar measure `mu` for `0 < δ` and `0 ≤ r`. -/
theorem integrable_rpow_div_add_norm_sub_rpow {δ r : ℝ} (hδ : 0 < δ) (hr : 0 ≤ r) (x : E) :
    Integrable (fun y : E ↦ r ^ δ / (r + ‖x - y‖) ^ ((Module.finrank ℝ E : ℝ) + δ)) mu := by
  rcases hr.eq_or_lt with rfl | hr
  · simp [Real.zero_rpow hδ.ne']
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  obtain ⟨hg₁, hg₂⟩ := integrable_rpow_div_add_norm_sub_rpow_majorants (mu := mu) hδ hr x
  have hcont : Continuous (fun y : E ↦ r ^ δ / (r + ‖x - y‖) ^ (n + δ)) := by
    refine continuous_const.div ?_ (fun y ↦ (Real.rpow_pos_of_pos (by positivity) _).ne')
    exact (continuous_const.add (continuous_const.sub continuous_id).norm).rpow_const
      fun y ↦ Or.inl (add_pos_of_pos_of_nonneg hr (norm_nonneg _)).ne'
  refine (hg₁.add hg₂).mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_rpow_div_add_norm_sub_rpow_le (mu := mu) hδ hr x] with y hy
  rw [Real.norm_of_nonneg (by positivity)]
  exact hy

/-- Uniform Haar-integral bound for the scale-`r` Poisson-type kernel
`y ↦ r ^ δ / (r + ‖x - y‖) ^ (dim E + δ)`: its integral over `E` is at most
`mu.real (ball 0 1) * (1 + dim E / δ)`, independent of `r ≥ 0` and `x ∈ E`. -/
theorem integral_rpow_div_add_norm_sub_rpow_le {δ r : ℝ} (hδ : 0 < δ) (hr : 0 ≤ r) (x : E) :
    ∫ y : E, r ^ δ / (r + ‖x - y‖) ^ ((Module.finrank ℝ E : ℝ) + δ) ∂mu ≤
      mu.real (ball (0 : E) 1) * (1 + (Module.finrank ℝ E : ℝ) / δ) := by
  rcases hr.eq_or_lt with rfl | hr
  · simp only [Real.zero_rpow hδ.ne', zero_div, integral_zero]; positivity
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  let g₁ : E → ℝ := (ball x r).indicator fun _ ↦ r ^ (-n)
  let g₂ : E → ℝ := (closedBall x r)ᶜ.indicator fun y ↦ r ^ δ * ‖x - y‖ ^ (-(n + δ))
  obtain ⟨hg₁, hg₂⟩ := integrable_rpow_div_add_norm_sub_rpow_majorants (mu := mu) hδ hr x
  -- The integral over the ball: `r ^ (-n)` times `μ (ball x r) = r ^ n * μ (ball 0 1)`.
  have hI₁ : ∫ y, g₁ y ∂mu = mu.real (ball (0 : E) 1) := by
    rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul]
    rw [mu.addHaar_real_ball_of_pos x hr, ← Real.rpow_natCast, Real.rpow_neg hr.le]
    field_simp
    ring
  -- The integral outside the ball, via the exterior-ball formula.
  have hI₂ : ∫ y, g₂ y ∂mu = mu.real (ball (0 : E) 1) * (n / δ) := by
    rw [integral_indicator isClosed_closedBall.measurableSet.compl, integral_const_mul,
      integral_norm_sub_rpow_compl_closedBall (mu := mu) (by linarith) hr.le x]
    rw [show n + -(n + δ) = -δ by ring, neg_neg]
    calc r ^ δ * (n * mu.real (ball (0 : E) 1) * (r ^ (-δ) / δ))
        = mu.real (ball (0 : E) 1) * (n / δ) * (r ^ δ * r ^ (-δ)) := by ring
      _ = mu.real (ball (0 : E) 1) * (n / δ) := by
          rw [← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero, mul_one]
  -- Compare with the two majorants and add the two integrals.
  calc ∫ y : E, r ^ δ / (r + ‖x - y‖) ^ (n + δ) ∂mu
      ≤ ∫ y : E, g₁ y + g₂ y ∂mu :=
        integral_mono_ae (integrable_rpow_div_add_norm_sub_rpow hδ hr.le x) (hg₁.add hg₂)
          (ae_rpow_div_add_norm_sub_rpow_le hδ hr x)
    _ = ∫ y : E, g₁ y ∂mu + ∫ y : E, g₂ y ∂mu := integral_add hg₁ hg₂
    _ = mu.real (ball (0 : E) 1) * (1 + n / δ) := by rw [hI₁, hI₂]; ring

/-- Uniform lower-integral bound for the scale-`r` Poisson-type kernel
`y ↦ r ^ δ / (r + ‖x - y‖) ^ (dim E + δ)`: its lower integral over `E` is at most
`ENNReal.ofReal (mu.real (ball 0 1) * (1 + dim E / δ))`, independent of `r ≥ 0` and `x ∈ E`. -/
theorem lintegral_rpow_div_add_norm_sub_rpow_le {δ r : ℝ} (hδ : 0 < δ) (hr : 0 ≤ r) (x : E) :
    ∫⁻ y : E, ENNReal.ofReal (r ^ δ / (r + ‖x - y‖) ^ ((Module.finrank ℝ E : ℝ) + δ)) ∂mu ≤
      ENNReal.ofReal (mu.real (ball (0 : E) 1) * (1 + (Module.finrank ℝ E : ℝ) / δ)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_rpow_div_add_norm_sub_rpow hδ hr x)
    (ae_of_all _ fun y ↦ by positivity)]
  exact ENNReal.ofReal_le_ofReal (integral_rpow_div_add_norm_sub_rpow_le hδ hr x)

end TauCeti
