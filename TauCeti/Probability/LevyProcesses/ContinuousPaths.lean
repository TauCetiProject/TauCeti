/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LevyProcesses.Triplet
import Mathlib.MeasureTheory.Measure.Portmanteau
import TauCeti.MeasureTheory.Measure.Continuity
import TauCeti.Probability.BrownianMotion.Regularity
import TauCeti.Probability.LevyProcesses.Gaussian
import TauCeti.Probability.LevyProcesses.SmallTime
import TauCeti.Topology.Closure
import TauCeti.Topology.Instances.NNReal.UniformGrid

/-!
# Lévy processes with continuous paths

Let `X` be a Lévy process whose law at time `1` has the Lévy–Khintchine triplet `(b, σ², ν)`. Its
paths are almost surely continuous exactly when `ν = 0`. If moreover `σ² ≠ 0`, then
`(X t - b t) / σ` is a Brownian motion: up to drift and scale, Brownian motion is the only Lévy
process with continuous paths and `σ² ≠ 0`. The deterministic drift `t ↦ b t` has continuous paths
and `σ² = 0`.

Let `r > 0` with `ν {|x| = r} = 0`; there are arbitrarily small such `r`. If the paths are
continuous, the increments over the intervals `[i / n, (i + 1) / n]`, `i < n`, are all smaller than
`r` in absolute value with probability tending to `1`, whereas the probability that none of them
exceeds `r` in absolute value tends to `exp (-ν {|x| > r})`. So `ν` does not charge `{|x| > r}`.
Conversely, if `ν = 0`, the laws of `X` are Gaussian, and the Kolmogorov–Chentsov
theorem for Brownian motion gives a modification of `X` with continuous paths. When the paths of `X`
are right-continuous, `X` and this modification almost surely agree at all times at once. Without
right-continuity they need not: see
`TauCeti.exists_isLevyProcessInLaw_forall_not_isRightContinuous`.

## Main results

* `TauCeti.IsLevyProcessInLaw.levyMeasure_eq_zero_of_ae_continuous`: a Lévy process in law with
  almost surely continuous paths has Lévy measure `0`.
* `TauCeti.IsLevyProcessInLaw.exists_continuous_modification`: a Lévy process in law with Lévy
  measure `0` has a modification with continuous paths.
* `TauCeti.IsLevyProcess.ae_continuous_iff`: the paths of a Lévy process are almost surely
  continuous iff its Lévy measure is `0`.
* `TauCeti.IsLevyProcess.isBrownianReal_sub_div`: if `ν = 0` and `σ² ≠ 0`, then `(X t - b t) / σ`
  is a Brownian motion.

## References

* K. Sato, *Lévy Processes and Infinitely Divisible Distributions*, Cambridge Studies in
  Advanced Mathematics 68, Cambridge University Press, 1999, Theorem 21.1.
* A. Papapantoleon, *An introduction to Lévy processes with applications in finance*, lecture
  notes, 2008, §2.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
  {T : LevyTriplet}

namespace TauCeti

/-- If almost every path of a Lévy process in law is continuous, then its Lévy measure is `0`. -/
theorem IsLevyProcessInLaw.levyMeasure_eq_zero_of_ae_continuous (hX : IsLevyProcessInLaw X P)
    (hT : HasLevyTriplet (P.map (X 1)) T) (hc : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω) :
    T.levyMeasure = 0 := by
  have := hX.isProbabilityMeasure
  by_contra hν
  obtain ⟨x, hx, hxpos⟩ := LevyTriplet.exists_measureReal_abs_gt_pos hν
  -- Choose `r ∈ (0, x)` such that `ν` does not charge `{|y| = r}`.
  obtain ⟨r, ⟨hr, hrx⟩, hfr⟩ := exists_null_frontier_thickening T.levyMeasure {0} hx
  have hs : {y : ℝ | r < |y|} = (Metric.closedBall 0 r)ᶜ := by ext; simp
  have hfr' : T.levyMeasure (frontier {y | r < |y|}) = 0 := by
    rw [hs, frontier_compl, frontier_closedBall _ hr.ne']
    rwa [Metric.thickening_singleton, frontier_ball _ hr.ne'] at hfr
  have hlim := hX.tendsto_measureReal_forall_sub_notMem hT hr
    (ofPred_subset_ofPred.2 fun _ ↦ le_of_lt) hfr'
  -- On a continuous path, the increments over fine grids are smaller than `r`.
  have hone : Tendsto (fun n : ℕ ↦ P.real {ω | ∀ i < n,
      dist (X ((i + 1) / n) ω) (X (i / n) ω) < r}) atTop (𝓝 1) := by
    simpa [measureReal_def, Function.comp_def] using
      (ENNReal.tendsto_toReal (measure_ne_top P univ)).comp <| tendsto_measure_of_ae_eventually_mem
        (hc.mono fun ω hω ↦ hω.continuousOn.eventually_forall_dist_div_lt hr)
  have hexp := le_of_tendsto_of_tendsto' hone hlim fun n ↦ measureReal_mono <|
    ofPred_subset_ofPred.2 fun ω hω i hi his ↦
      (hω i hi).not_gt (by simpa [Real.dist_eq] using his)
  rw [Real.one_le_exp_iff, neg_nonneg] at hexp
  exact hxpos.not_ge ((measureReal_mono (ofPred_subset_ofPred.2 fun _ ↦ hrx.trans)
    (T.measure_abs_gt_lt_top hr).ne).trans hexp)

/-- A Lévy process in law with Lévy measure `0` has a modification with measurable coordinates, all
of whose paths are continuous. Its own paths need not be continuous. -/
theorem IsLevyProcessInLaw.exists_continuous_modification (hX : IsLevyProcessInLaw X P)
    (hT : HasLevyTriplet (P.map (X 1)) T) (hν : T.levyMeasure = 0) :
    ∃ Y : ℝ≥0 → Ω → ℝ, (∀ t, Measurable (Y t)) ∧ (∀ ω, Continuous (Y · ω)) ∧
      ∀ t, Y t =ᵐ[P] X t := by
  have h1 := hT.eq_gaussianReal hν
  rcases eq_or_ne T.gaussVar 0 with hσ | hσ
  · -- If `σ² = 0`, then `X t = b t` almost surely.
    refine ⟨fun t _ ↦ t * T.drift, fun _ ↦ measurable_const, fun _ ↦ by fun_prop, fun t ↦ ?_⟩
    have h := hX.map_eval_eq_gaussianReal h1 t
    rw [hσ, mul_zero, gaussianReal_zero_var] at h
    exact (HasLaw.mk (hX.aemeasurable t) h).ae_eq_of_dirac.symm
  · -- Otherwise `(X t - b t) / σ` is a pre-Brownian motion.
    obtain ⟨W, hWm, hWc, -, hW⟩ :=
      (hX.isPreBrownianReal_sub_div h1 hσ).exists_continuous_modification
    refine ⟨fun t ω ↦ √T.gaussVar * W t ω + T.drift * t, fun t ↦ ?_, fun ω ↦ ?_, fun t ↦ ?_⟩
    · have := hWm t
      fun_prop
    · have := hWc ω
      fun_prop
    · filter_upwards [hW t] with ω hω
      rw [hω, mul_div_cancel₀ _ (by simpa using hσ), sub_add_cancel]

/-- **Lévy processes with continuous paths** (Sato, Theorem 21.1). If the law of `X 1` has the
triplet `T`, the paths of the Lévy process `X` are almost surely continuous iff the Lévy measure of
`T` is `0`. -/
theorem IsLevyProcess.ae_continuous_iff (hX : IsLevyProcess X P)
    (hT : HasLevyTriplet (P.map (X 1)) T) :
    (∀ᵐ ω ∂P, Continuous fun t ↦ X t ω) ↔ T.levyMeasure = 0 := by
  refine ⟨hX.levyMeasure_eq_zero_of_ae_continuous hT, fun hν ↦ ?_⟩
  obtain ⟨Y, -, hY, hYX⟩ := hX.exists_continuous_modification hT hν
  -- Both paths are right-continuous, and they agree on a countable dense set of times.
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  filter_upwards [hX.ae_isCadlag, (ae_ball_iff hDc).2 fun t _ ↦ hYX t] with ω hω hD
  exact (hY ω).congr fun t ↦ tendsto_nhds_unique_of_frequently_eq
    ((hY ω).isRightContinuous t) (hω.isRightContinuous t)
    ((hDd.frequently_mem_nhdsWithin isOpen_Ioi).mono fun s hs ↦ hD s hs)

/-- **Brownian motion with drift.** If the law of `X 1` has the triplet `(b, σ², 0)` with
`σ² ≠ 0`, then the Lévy process `X` is a Brownian motion with drift: `(X t - b t) / σ` is a
Brownian motion. -/
theorem IsLevyProcess.isBrownianReal_sub_div (hX : IsLevyProcess X P)
    (hT : HasLevyTriplet (P.map (X 1)) T) (hν : T.levyMeasure = 0) (hσ : T.gaussVar ≠ 0) :
    IsBrownianReal (fun t ω ↦ (X t ω - T.drift * t) / √T.gaussVar) P where
  toIsPreBrownianReal := hX.isPreBrownianReal_sub_div (hT.eq_gaussianReal hν) hσ
  cont := ((hX.ae_continuous_iff hT).2 hν).mono fun ω hω ↦ by fun_prop

end TauCeti
