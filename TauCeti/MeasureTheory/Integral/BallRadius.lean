/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Continuity of integrals over balls in the radius and the centre

If the spheres of a pseudo-metric space are null and `g` is integrable on `s`, the integral
`∫_{B_r(x) ∩ s} g` is a jointly continuous function of the radius `r` and the centre `x`
(`TauCeti.continuous_setIntegral_ball_inter`): off the sphere `S_r(x)`, which is null, the
indicator of `B_r(x)` is locally constant in `(r, x)`. This applies, for instance, to an additive
Haar measure on a nontrivial finite-dimensional normed space
(`MeasureTheory.Measure.addHaar_sphere`). It is the integral counterpart, with a moving centre, of
the continuity of the measure of a ball in its radius
(`MeasureTheory.Measure.continuous_measure_ball_of_measure_sphere_eq_zero`).

## Main statements

* `TauCeti.continuous_setIntegral_ball_inter`: for null spheres and `g` integrable on `s`,
  `∫_{B_r(x) ∩ s} g` is continuous in `(r, x)`.
* `TauCeti.tendsto_setIntegral_compl_closedBall`: for `g` integrable outside some closed ball
  `closedBall c R₀`, the exterior integral `∫_{(closedBall c s)ᶜ} g` tends to `0` as `s → ∞`.
-/

public section

open Filter MeasureTheory Metric Set

namespace TauCeti

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X}

/-- **Integrals over moving balls.** If the spheres of `X` are `μ`-null, as the spheres of an
additive Haar measure on a nontrivial finite-dimensional normed space are
(`MeasureTheory.Measure.addHaar_sphere`), and `g` is integrable on `s`, then the integral
`∫_{B_r(x) ∩ s} g` is a jointly continuous function of the radius `r` and the centre `x`. -/
theorem continuous_setIntegral_ball_inter {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (hμ : ∀ x r, μ (sphere x r) = 0) {g : X → G} {s : Set X} (hg : IntegrableOn g s μ) :
    Continuous fun p : ℝ × X ↦ ∫ y in ball p.2 p.1 ∩ s, g y ∂μ := by
  have heq : (fun p : ℝ × X ↦ ∫ y in ball p.2 p.1 ∩ s, g y ∂μ) =
      fun p ↦ ∫ y in s, (ball p.2 p.1).indicator g y ∂μ := by
    funext p
    rw [setIntegral_indicator measurableSet_ball, inter_comm]
  rw [heq, continuous_iff_continuousAt]
  rintro ⟨r, x⟩
  refine continuousAt_of_dominated (bound := fun y ↦ ‖g y‖)
    (.of_forall fun _ ↦ hg.aestronglyMeasurable.indicator measurableSet_ball)
    (.of_forall fun _ ↦ .of_forall fun _ ↦ norm_indicator_le_norm_self _ _) hg.norm ?_
  -- Off the null sphere `S_r(x)` the indicator of `B_r(x)` is locally constant in `(r, x)`.
  refine ae_restrict_of_ae ((measure_eq_zero_iff_ae_notMem.1 (hμ x r)).mono fun y hy ↦ ?_)
  have hdist : Continuous fun p : ℝ × X ↦ dist y p.2 := continuous_const.dist continuous_snd
  rcases lt_or_gt_of_ne (fun h ↦ hy (mem_sphere.2 h) : dist y x ≠ r) with h | h
  · refine ContinuousAt.congr (f := fun _ ↦ g y) continuousAt_const ?_
    filter_upwards [hdist.continuousAt.eventually_lt continuous_fst.continuousAt h] with p hp
    exact (indicator_of_mem (mem_ball.2 hp) g).symm
  · refine ContinuousAt.congr (f := fun _ ↦ (0 : G)) continuousAt_const ?_
    filter_upwards [continuous_fst.continuousAt.eventually_lt hdist.continuousAt h] with p hp
    exact (indicator_of_notMem (fun h' ↦ (mem_ball.1 h').not_gt hp) g).symm

/-- **Exterior integral tails vanish.** If `g` is integrable on the complement `(closedBall c R₀)ᶜ`
of some closed ball, then `∫ y in (closedBall c s)ᶜ, g y ∂μ` tends to `0` as `s → ∞`. -/
theorem tendsto_setIntegral_compl_closedBall {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (c : X) {g : X → G} {R₀ : ℝ} (hg : IntegrableOn g (closedBall c R₀)ᶜ μ) :
    Tendsto (fun s : ℝ ↦ ∫ y in (closedBall c s)ᶜ, g y ∂μ) atTop (nhds 0) := by
  have hI : (⋂ s : ℝ, (closedBall c s)ᶜ) = ∅ := by
    ext y
    simp only [mem_iInter, mem_compl_iff, mem_closedBall, mem_empty_iff_false, iff_false,
      not_forall, not_not]
    exact ⟨dist y c, le_rfl⟩
  simpa [hI] using tendsto_setIntegral_of_antitone (fun _ ↦ measurableSet_closedBall.compl)
    (fun _ _ h ↦ compl_subset_compl.2 (closedBall_subset_closedBall h)) ⟨R₀, hg⟩

end TauCeti
