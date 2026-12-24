/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Continuity of integrals over balls in the radius and the centre

If the sphere `S_{r p₀}(c p₀)` is null and the integrands `g p` are a.e. strongly measurable on
`s` near `p₀`, dominated near `p₀` by an integrable function on `s`, and continuous in `p` at `p₀`
for almost every point of `s`, then `p ↦ ∫_{B_{r p}(c p) ∩ s} g p` is continuous at `p₀` when `c`
and `r` are continuous at `p₀` (`TauCeti.continuousAt_setIntegral_ball_inter_of_dominated`): off
the null sphere, the indicator of `B_{r p}(c p)` is locally constant. For a jointly continuous
integrand on a proper space with a locally finite measure, compactness supplies the dominating
bound (`Continuous.continuousAt_setIntegral_ball`). For a fixed integrable function and all spheres
null, `∫_{B_r(x) ∩ s} g` is jointly continuous in `(r, x)`
(`TauCeti.continuous_setIntegral_ball_inter`). This applies, for instance, to an additive Haar
measure on a nontrivial finite-dimensional normed space (`MeasureTheory.Measure.addHaar_sphere`).
It is the integral counterpart, with a moving centre, of the continuity of the measure of a ball
in its radius (`MeasureTheory.Measure.continuous_measure_ball_of_measure_sphere_eq_zero`).

## Main statements

* `TauCeti.continuousAt_setIntegral_ball_inter_of_dominated`: dominated continuity of
  `p ↦ ∫_{B_{r p}(c p) ∩ s} g p` at `p₀` when the sphere at `p₀` is null.
* `Continuous.continuousAt_setIntegral_ball`: continuity of `p ↦ ∫_{B_{r p}(c p)} g p` at `p₀`
  for a jointly continuous integrand on a proper space when the sphere at `p₀` is null.
* `TauCeti.continuous_setIntegral_ball_inter`: for null spheres and `g` integrable on `s`,
  `∫_{B_r(x) ∩ s} g` is continuous in `(r, x)`.
-/

public section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace TauCeti

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X}

/-- **Dominated continuity of integrals over moving balls.** If the sphere `S_{r p₀}(c p₀)` is
`μ`-null, the centres `c` and radii `r` are continuous at `p₀`, and the integrands `g p` are
measurable, dominated on `s` by an integrable function `bound` near `p₀`, and continuous at `p₀`
for `μ`-almost every point of `s`, then `p ↦ ∫_{B_{r p}(c p) ∩ s} g p` is continuous at `p₀`. -/
theorem continuousAt_setIntegral_ball_inter_of_dominated {T G : Type*}
    [TopologicalSpace T] [FirstCountableTopology T] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {s : Set X} {g : T → X → G} {c : T → X} {r : T → ℝ} {p₀ : T} {bound : X → ℝ}
    (hμ : μ (sphere (c p₀) (r p₀)) = 0) (hc : ContinuousAt c p₀) (hr : ContinuousAt r p₀)
    (hmeas : ∀ᶠ p in 𝓝 p₀, AEStronglyMeasurable (g p) (μ.restrict s))
    (hbound : ∀ᶠ p in 𝓝 p₀, ∀ᵐ y ∂μ.restrict s, ‖g p y‖ ≤ bound y)
    (hint : IntegrableOn bound s μ)
    (hcont : ∀ᵐ y ∂μ.restrict s, ContinuousAt (fun p ↦ g p y) p₀) :
    ContinuousAt (fun p ↦ ∫ y in ball (c p) (r p) ∩ s, g p y ∂μ) p₀ := by
  have heq : (fun p ↦ ∫ y in ball (c p) (r p) ∩ s, g p y ∂μ) =
      fun p ↦ ∫ y in s, (ball (c p) (r p)).indicator (g p) y ∂μ := by
    funext p
    rw [setIntegral_indicator measurableSet_ball, inter_comm]
  rw [heq]
  refine continuousAt_of_dominated (bound := bound)
    (hmeas.mono fun p hp ↦ hp.indicator measurableSet_ball)
    (hbound.mono fun p hp ↦ hp.mono fun y hy ↦ (norm_indicator_le_norm_self _ _).trans hy) hint ?_
  -- Off the null sphere `S_{r p₀}(c p₀)` the indicator of `B_{r p}(c p)` is locally constant.
  filter_upwards [ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 hμ), hcont] with y hy hgy
  have hdist : ContinuousAt (fun p : T ↦ dist y (c p)) p₀ := continuousAt_const.dist hc
  rcases lt_or_gt_of_ne (fun h ↦ hy (mem_sphere.2 h) : dist y (c p₀) ≠ r p₀) with h | h
  · refine hgy.congr ?_
    filter_upwards [hdist.eventually_lt hr h] with p hp
    exact (indicator_of_mem (mem_ball.2 hp) _).symm
  · refine ContinuousAt.congr (f := fun _ ↦ (0 : G)) continuousAt_const ?_
    filter_upwards [hr.eventually_lt hdist h] with p hp
    exact (indicator_of_notMem (fun h' ↦ (mem_ball.1 h').not_gt hp) _).symm

/-- **Integrals over moving balls for a jointly continuous integrand.** On a proper space with a
locally finite measure, if `g` is jointly continuous, the centres `c` and radii `r` are continuous
at `p₀`, and the sphere `S_{r p₀}(c p₀)` is `μ`-null, then `p ↦ ∫_{B_{r p}(c p)} g p` is
continuous at `p₀`. -/
theorem _root_.Continuous.continuousAt_setIntegral_ball {T G : Type*}
    [TopologicalSpace T] [FirstCountableTopology T] [WeaklyLocallyCompactSpace T]
    [ProperSpace X] [IsLocallyFiniteMeasure μ] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : T → X → G} (hg : Continuous (Function.uncurry g)) {c : T → X} {r : T → ℝ} {p₀ : T}
    (hc : ContinuousAt c p₀) (hr : ContinuousAt r p₀) (hμ : μ (sphere (c p₀) (r p₀)) = 0) :
    ContinuousAt (fun p ↦ ∫ y in ball (c p) (r p), g p y ∂μ) p₀ := by
  obtain ⟨U, hUc, hUn⟩ := exists_compact_mem_nhds p₀
  set K := closedBall (c p₀) (r p₀ + 2)
  have hKc : IsCompact K := isCompact_closedBall _ _
  obtain ⟨M, hM⟩ := (hUc.prod hKc).exists_bound_of_continuousOn hg.continuousOn
  have hnear : ∀ᶠ p in 𝓝 p₀, p ∈ U ∧ dist (c p) (c p₀) < 1 ∧ r p < r p₀ + 1 :=
    (Filter.Eventually.and (hUn : ∀ᶠ p in 𝓝 p₀, p ∈ U)
      ((hc.eventually (ball_mem_nhds (c p₀) one_pos)).and
        (hr.eventually (gt_mem_nhds (by linarith)))))
  have heq : (fun p ↦ ∫ y in ball (c p) (r p) ∩ K, g p y ∂μ) =ᶠ[𝓝 p₀]
      fun p ↦ ∫ y in ball (c p) (r p), g p y ∂μ := by
    filter_upwards [hnear] with p hp
    have hsub : ball (c p) (r p) ⊆ K := fun y hy ↦
      mem_closedBall.2 <| by linarith [dist_triangle y (c p) (c p₀), mem_ball.1 hy, hp.2.1, hp.2.2]
    rw [inter_eq_left.2 hsub]
  refine (continuousAt_setIntegral_ball_inter_of_dominated hμ hc hr
    (.of_forall fun p ↦ (hg.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (hnear.mono fun p hp ↦ (ae_restrict_mem measurableSet_closedBall).mono fun y hy ↦
      hM (p, y) ⟨hp.1, hy⟩)
    (integrableOn_const hKc.measure_lt_top.ne)
    (.of_forall fun y ↦ (hg.comp (continuous_id.prodMk continuous_const)).continuousAt)).congr heq

/-- **Integrals over moving balls.** If the spheres of `X` are `μ`-null, as the spheres of an
additive Haar measure on a nontrivial finite-dimensional normed space are
(`MeasureTheory.Measure.addHaar_sphere`), and `g` is integrable on `s`, then the integral
`∫_{B_r(x) ∩ s} g` is a jointly continuous function of the radius `r` and the centre `x`. -/
theorem continuous_setIntegral_ball_inter {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (hμ : ∀ x r, μ (sphere x r) = 0) {g : X → G} {s : Set X} (hg : IntegrableOn g s μ) :
    Continuous fun p : ℝ × X ↦ ∫ y in ball p.2 p.1 ∩ s, g y ∂μ :=
  continuous_iff_continuousAt.2 fun ⟨r, x⟩ ↦
    continuousAt_setIntegral_ball_inter_of_dominated (hμ x r) continuousAt_snd continuousAt_fst
      (.of_forall fun _ ↦ hg.aestronglyMeasurable)
      (.of_forall fun _ ↦ .of_forall fun _ ↦ le_rfl) hg.norm
      (.of_forall fun _ ↦ continuousAt_const)

end TauCeti
