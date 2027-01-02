/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.CDF
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Recovering the mass of a set from a distribution function of the distance

Let `F` be the distribution function `cdf ν` of a measure `ν` on the line, and let `s` be a nonempty
subset of a metric space. The functions `x ↦ F (n - n² dist(x, s))` take values in `[0, 1]`, and as
`n → ∞` they converge to `1` on the closure of `s` and to `0` off it. So their integrals against a
finite measure `μ` converge to `μ (closure s)`. Unlike the indicator of `s`, each of these
functions is `F` composed with a Lipschitz function. This passes an inequality for integrals of
`F ∘ f`, with `f` Lipschitz, to the measure of closed sets.

## Main results

* `ProbabilityTheory.tendsto_integral_cdf_sub_mul_infDist`: the convergence of the integrals.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace ProbabilityTheory

/-- For a measure `ν` on the line, a finite measure `μ` on a pseudometric space with measurable open
sets, and a nonempty set `s`, the integrals of `x ↦ cdf ν (n - n² dist(x, s))` against `μ` converge
to `μ (closure s)`. For empty `s` the distance is `0` by convention, and the limit is the total mass
instead. -/
theorem tendsto_integral_cdf_sub_mul_infDist {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (ν : Measure ℝ) (μ : Measure X)
    [IsFiniteMeasure μ] {s : Set X} (hs : s.Nonempty) :
    Tendsto (fun n : ℕ ↦ ∫ x, cdf ν (n - n ^ 2 * Metric.infDist x s) ∂μ) atTop
      (𝓝 (μ.real (closure s))) := by
  rw [← integral_indicator_one isClosed_closure.measurableSet]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ 1) (fun n ↦ ?_)
    (integrable_const 1) (fun n ↦ .of_forall fun x ↦ ?_) (.of_forall fun x ↦ ?_)
  · exact ((monotone_cdf ν).measurable.comp (by fun_prop)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (cdf_nonneg _ _)]
    exact cdf_le_one _ _
  by_cases hx : x ∈ closure s
  · simp only [(Metric.mem_closure_iff_infDist_zero hs).1 hx, mul_zero, sub_zero,
      indicator_of_mem hx, Pi.one_apply]
    exact (tendsto_cdf_atTop ν).comp tendsto_natCast_atTop_atTop
  · rw [indicator_of_notMem hx]
    have hd : 0 < Metric.infDist x s :=
      Metric.infDist_nonneg.lt_of_ne' fun h ↦ hx ((Metric.mem_closure_iff_infDist_zero hs).2 h)
    have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - n * Metric.infDist x s)) atTop atBot :=
      tendsto_natCast_atTop_atTop.atTop_mul_atBot₀ (tendsto_const_nhds.add_atBot
        (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hd)))
    refine ((tendsto_cdf_atBot ν).comp h1).congr fun n ↦ ?_
    simp only [Function.comp_apply]
    ring_nf

end ProbabilityTheory
