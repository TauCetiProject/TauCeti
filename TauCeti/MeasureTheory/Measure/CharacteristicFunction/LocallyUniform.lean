/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import TauCeti.MeasureTheory.Measure.Portmanteau
import TauCeti.Analysis.Bochner.CharFun.Basic
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Continuity

/-!
# Locally uniform convergence of characteristic functions

The characteristic function of a measure `μ` on a real inner product space has a modulus of
continuity controlled by the mass of `μ` outside a ball: frequencies at distance `δ` give values
at distance at most `R δ μ(E) + 2 μ{‖x‖ > R}`, for every radius `R ≥ 0`. Weak convergence of
probability measures along any filter implies that their characteristic functions converge
uniformly on a neighbourhood of every point, hence uniformly on compact sets.

## Main results

* `MeasureTheory.Measure.norm_charFun_sub_charFun_le`: for a measure `μ`, `0 ≤ R` and
  frequencies `s`, `t`,
  `‖charFun μ s - charFun μ t‖ ≤ R * ‖s - t‖ * μ.real univ + 2 * μ.real {x | R < ‖x‖}`.
* `TauCeti.tendstoLocallyUniformly_charFun`: if `μ i → μ₀` weakly along any filter, then
  `charFun (μ i) → charFun μ₀` locally uniformly; consequently
  `TauCeti.tendsto_charFun_apply_of_tendsto`: `charFun (μ i) (s i) → charFun μ₀ s₀` when also
  `s i → s₀`.

## References

* V. V. Petrov, *Sums of Independent Random Variables*, Springer, 1975, Theorem I.9, p. 15.
-/

public section

open MeasureTheory Filter Set Complex
open scoped Topology RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E]

/-- **Locally uniform convergence of characteristic functions.** If probability measures `μ i`
on a real inner product space converge weakly to `μ₀` along a filter `l`, their characteristic
functions converge to that of `μ₀` uniformly on a neighbourhood of every frequency, hence
uniformly on compact sets. -/
theorem tendstoLocallyUniformly_charFun {ι : Type*} {l : Filter ι} {μ : ι → ProbabilityMeasure E}
    {μ₀ : ProbabilityMeasure E} (h : Tendsto μ l (𝓝 μ₀)) :
    TendstoLocallyUniformly (fun i t ↦ charFun (μ i : Measure E) t)
      (charFun (μ₀ : Measure E)) l := by
  rw [Metric.tendstoLocallyUniformly_iff]
  intro ε hε t₀
  set η := ε / 5 with hη
  have hη0 : 0 < η := by positivity
  -- Eventually the `μ i` give mass at most `η` to the complement of a ball of radius `R`.
  obtain ⟨R, hR⟩ := ProbabilityMeasure.exists_measure_nndist_ge_le_of_tendsto h 0
    (ENNReal.ofReal_pos.2 hη0)
  have hpt : Tendsto (fun i ↦ charFun (μ i : Measure E) t₀) l
      (𝓝 (charFun (μ₀ : Measure E) t₀)) := by
    simp_rw [charFun_eq_integral_innerProbChar]
    exact (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).1 h _
  have hμ₀ : ∀ᶠ y in 𝓝 t₀, dist (charFun (μ₀ : Measure E) y) (charFun (μ₀ : Measure E) t₀) < η :=
    ((continuous_charFun_of_opensMeasurableSpace (μ := (μ₀ : Measure E))).tendsto t₀).eventually
      (Metric.ball_mem_nhds _ hη0)
  refine ⟨_, inter_mem hμ₀ (Metric.ball_mem_nhds t₀ (by positivity : 0 < η / (R + 1))), ?_⟩
  filter_upwards [hR, (Metric.tendsto_nhds.1 hpt) η hη0] with i hi hi' y
    ⟨(hy₀ : dist _ _ < η), hy⟩
  -- The tail of `μ i` outside the ball of radius `R`, and the modulus of continuity at `t₀`.
  have htail : (μ i : Measure E).real {x | (R : ℝ) < ‖x‖} ≤ η := by
    refine (measureReal_mono fun x hx ↦ ?_).trans (ENNReal.toReal_le_of_le_ofReal hη0.le hi)
    simp only [mem_ofPred_eq, ← NNReal.coe_le_coe, coe_nnDist, dist_zero_left] at hx ⊢
    exact hx.le
  have hRy : (R : ℝ) * ‖y - t₀‖ < η := by
    rw [Metric.mem_ball, dist_eq_norm, lt_div_iff₀ (by positivity)] at hy
    nlinarith [norm_nonneg (y - t₀), R.coe_nonneg]
  have hi_mod := (μ i : Measure E).norm_charFun_sub_charFun_le R.coe_nonneg y t₀
  rw [probReal_univ, mul_one] at hi_mod
  calc dist (charFun (μ₀ : Measure E) y) (charFun (μ i : Measure E) y)
      ≤ dist (charFun (μ₀ : Measure E) y) (charFun (μ₀ : Measure E) t₀) +
          dist (charFun (μ i : Measure E) t₀) (charFun (μ₀ : Measure E) t₀) +
          ‖charFun (μ i : Measure E) y - charFun (μ i : Measure E) t₀‖ := by
        rw [← dist_eq_norm, dist_comm (charFun (μ i : Measure E) t₀),
          dist_comm (charFun (μ i : Measure E) y)]
        exact dist_triangle4 _ _ _ _
    _ < η + η + 3 * η := by linarith
    _ = ε := by rw [hη]; ring

/-- If probability measures `μ i` converge weakly to `μ₀` and frequencies `s i` converge to `s₀`
along a filter, then `charFun (μ i) (s i)` converges to `charFun μ₀ s₀`. -/
theorem tendsto_charFun_apply_of_tendsto {ι : Type*} {l : Filter ι}
    {μ : ι → ProbabilityMeasure E} {μ₀ : ProbabilityMeasure E} (h : Tendsto μ l (𝓝 μ₀))
    {s : ι → E} {s₀ : E} (hs : Tendsto s l (𝓝 s₀)) :
    Tendsto (fun i ↦ charFun (μ i : Measure E) (s i)) l (𝓝 (charFun (μ₀ : Measure E) s₀)) :=
  (tendstoLocallyUniformly_charFun h).tendsto_comp
    continuous_charFun_of_opensMeasurableSpace.continuousAt hs

end TauCeti
