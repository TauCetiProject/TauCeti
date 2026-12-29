/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LargeDeviations.Weak
import TauCeti.Analysis.SpecialFunctions.Log.ENNRealLog.Basic
import TauCeti.Topology.Semicontinuity.Basic

/-!
# The weak large deviation principle from asymptotics on balls

Let `μ i`, `i` along a filter `l`, be measures on a pseudometric space, with an inverse speed `ε`
that is eventually positive and tends to `0`. Write `limsup ε i * log (μ i (ball x δ))` for the
upper rate of the ball of radius `δ` around `x`, and similarly for the lower rate with `liminf`.
Suppose that at every point `x` the upper rate of the balls around `x` tends to `-I x` as `δ`
decreases to `0`, and that the lower rate of every ball around `x` is at least `-I x`. Then `I`
is lower semicontinuous and the family satisfies the weak large deviation principle with rate
function `I`. The lower semicontinuity is a conclusion, not a hypothesis: `-I x` is the infimum of
the upper rates of the neighbourhoods of `x`, and a ball around `x` is a neighbourhood of every
point close to `x`.

In particular this applies when, as in the textbook statement, both the upper and the lower rate
of the balls around `x` tend to `-I x`: the lower rate of a ball is monotone in the radius, so it
is then at least `-I x` for every radius.

## Main results

* `Filter.Tendsto.iInf_nhds_limsup_coe_mul_log_measure_eq_of_tendsto_ball`: if the upper rate
  of the balls around `x` tends to `b` as the radius decreases to `0`, then `b` is the infimum of
  the upper rates of the neighbourhoods of `x`.
* `TauCeti.Probability.lowerSemicontinuous_of_tendsto_limsup_ball`: if at every point `x` the upper
  rate of the balls around `x` tends to `-I x`, then `I` is lower semicontinuous.
* `TauCeti.Probability.hasWeakLDP_of_ball`: the weak large deviation principle from the
  asymptotics of the rates of balls.

## References

* A. Dembo, O. Zeitouni, *Large Deviations Techniques and Applications*, 2nd ed., Springer
  (1998), Theorem 4.1.11, p. 120.
* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press (2010), Theorem D.5 and Corollary D.6, p. 428.
-/

public section

open Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal

variable {ι Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] {l : Filter ι} {ε : ι → ℝ≥0}
  {μ : ι → Measure Y} {I : Y → ℝ≥0∞}

/-- If the upper rate `limsup ε i * log (μ i (ball x δ))` of the balls around `x` tends to `b` as
the radius `δ` decreases to `0`, then `b` is the infimum over the neighbourhoods `U` of `x` of the
upper rates `limsup ε i * log (μ i U)`. -/
theorem Filter.Tendsto.iInf_nhds_limsup_coe_mul_log_measure_eq_of_tendsto_ball {x : Y} {b : EReal}
    (hup : Tendsto
      (fun δ ↦ limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i (ball x δ))) l)
      (𝓝[>] 0) (𝓝 b)) :
    ⨅ U ∈ 𝓝 x, limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i U)) l = b := by
  refine le_antisymm (ge_of_tendsto hup (eventually_nhdsWithin_of_forall fun δ hδ ↦
    biInf_le _ (ball_mem_nhds x hδ))) (le_iInf₂ fun U hU ↦ ?_)
  refine le_of_tendsto hup ?_
  filter_upwards [(eventually_ball_subset hU).filter_mono nhdsWithin_le_nhds] with t ht
  exact TauCeti.ENNReal.limsup_coe_mul_log_mono (.of_forall fun i ↦ measure_mono ht)

namespace TauCeti.Probability

/-- If at every point `x` the upper rate `limsup ε i * log (μ i (ball x δ))` of the balls around
`x` tends to `-I x` as the radius `δ` decreases to `0`, then `I` is lower semicontinuous. -/
theorem lowerSemicontinuous_of_tendsto_limsup_ball
    (hup : ∀ x, Tendsto
      (fun δ ↦ limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i (ball x δ))) l)
      (𝓝[>] 0) (𝓝 (-(I x : EReal)))) :
    LowerSemicontinuous I := by
  have h : LowerSemicontinuous (fun x ↦ OrderDual.toDual (-(I x : EReal))) := by
    simp only [← fun x ↦ (hup x).iInf_nhds_limsup_coe_mul_log_measure_eq_of_tendsto_ball]
    exact TauCeti.lowerSemicontinuous_iSup_nhds (β := ERealᵒᵈ) fun U ↦
      OrderDual.toDual (limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i U)) l)
  intro x c hc
  filter_upwards [h x (OrderDual.toDual (-(c : EReal)))
    (EReal.neg_lt_neg_iff.2 (EReal.coe_ennreal_lt_coe_ennreal_iff.2 hc))] with y hy
  exact EReal.coe_ennreal_lt_coe_ennreal_iff.1 (EReal.neg_lt_neg_iff.1 hy)

/-- **The weak large deviation principle from balls.** Let the inverse speed `ε` be eventually
positive and tend to `0`. Suppose that at every point `x` the upper rate
`limsup ε i * log (μ i (ball x δ))` of the balls around `x` tends to `-I x` as the radius `δ`
decreases to `0`, and that every ball around `x` has lower rate
`liminf ε i * log (μ i (ball x δ))` at least `-I x`. Then `I` is lower semicontinuous and the
family `μ` satisfies the weak large deviation principle with rate function `I`. -/
theorem hasWeakLDP_of_ball
    (hup : ∀ x, Tendsto
      (fun δ ↦ limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i (ball x δ))) l)
      (𝓝[>] 0) (𝓝 (-(I x : EReal))))
    (hlow : ∀ x, ∀ δ > 0,
      -(I x : EReal) ≤ liminf (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (μ i (ball x δ))) l)
    (hε : Tendsto ε l (𝓝 0)) (hpos : ∀ᶠ i in l, 0 < ε i) :
    HasWeakLDP l ε μ I := by
  refine hasWeakLDP_of_forall_nhds
    (fun x ↦ (hup x).iInf_nhds_limsup_coe_mul_log_measure_eq_of_tendsto_ball.le)
    (fun x U hU ↦ ?_) (lowerSemicontinuous_of_tendsto_limsup_ball hup) hε hpos
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.1 hU
  exact (hlow x δ hδ).trans (ENNReal.liminf_coe_mul_log_mono (.of_forall fun i ↦ measure_mono hδU))

end TauCeti.Probability
