/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Weak topology on probability measures

`MeasureTheory.ProbabilityMeasure.isInducing_integral_boundedContinuousFunction` identifies
the weak topology on probability measures with the topology induced by all bounded continuous
real test integrals. This provides a common interface for other families of tests determining
weak convergence.

If `κ x` is a probability measure depending weakly continuously on `x`, averaging it over a random
`x` with law `P` gives an average that is weakly continuous in `P`: this is
`Continuous.continuous_integral_integral`, stated with bounded continuous test functions.

The mass of a clopen set is weakly continuous in the probability measure, with values in `ℝ≥0∞`
(`MeasureTheory.ProbabilityMeasure.continuous_measure_of_isClopen`) and in `ℝ`
(`MeasureTheory.ProbabilityMeasure.continuous_measureReal_of_isClopen`).

For raw probability laws,
`MeasureTheory.Measure.tendsto_toProbabilityMeasure_iff_forall_integral_tendsto` translates weak
convergence of their bundled `ProbabilityMeasure` forms into convergence of bounded
continuous real test integrals. The general pointwise translation
`MeasureTheory.Measure.tendsto_toProbabilityMeasure_apply_iff` compares bundled probabilities in
`ℝ≥0` with raw measure values in `ℝ≥0∞` on an arbitrary set.

For finite measures, not assumed to be probability measures, convergence of the bounded continuous
real test integrals implies convergence of the mass of every clopen set
(`MeasureTheory.Measure.tendsto_measure_of_isClopen_of_forall_integral_tendsto`).
-/

public section

open Filter Topology
open scoped Topology BoundedContinuousFunction NNReal

namespace MeasureTheory.ProbabilityMeasure

/-- Bounded continuous real test integrals induce the weak topology on probability measures. -/
theorem isInducing_integral_boundedContinuousFunction
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] :
    IsInducing (fun ν : ProbabilityMeasure X ↦
      fun f : X →ᵇ ℝ ↦ ∫ x, f x ∂(ν : Measure X)) := by
  apply isInducing_iff_nhds.2
  intro ν
  apply le_antisymm
  · exact (continuous_pi continuous_integral).continuousAt.le_comap
  · exact tendsto_iff_forall_integral_tendsto.2 fun f ↦
      ((continuous_apply f).tendsto (fun g : X →ᵇ ℝ ↦ ∫ x, g x ∂(ν : Measure X))).comp
        tendsto_comap

/-- Let `κ x` be probability measures on `Y` depending weakly continuously on `x : X`. For a bounded
continuous `g : Y → E` with values in a real normed space, the integral of `g` against `κ x`,
averaged over `x` with law `P`, is weakly continuous in the probability measure `P`. If `E` is not
second countable, then `X` and `Y` are assumed to be. -/
theorem _root_.Continuous.continuous_integral_integral {X Y E : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopologyEither X E] [SecondCountableTopologyEither Y E]
    {κ : X → ProbabilityMeasure Y} (hκ : Continuous κ) (g : Y →ᵇ E) :
    Continuous fun P : ProbabilityMeasure X ↦ ∫ x, ∫ y, g y ∂(κ x : Measure Y) ∂(P : Measure X) :=
  continuous_integral_of_continuous_of_norm_le ‖g‖ ((continuous_integral g).comp hκ) fun x ↦
    g.norm_integral_le_norm (κ x : Measure Y)

/-- The mass of a clopen set, as a value in `ℝ≥0∞`, is weakly continuous in the probability
measure. -/
theorem continuous_measure_of_isClopen {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] [HasOuterApproxClosed Ω] {E : Set Ω} (hE : IsClopen E) :
    Continuous fun μ : ProbabilityMeasure Ω => (μ : Measure Ω) E := by
  simp_rw [← ennreal_coeFn_eq_coeFn_toMeasure]
  exact ENNReal.continuous_coe.comp (continuous_iff_continuousAt.2 fun _ =>
    tendsto_measure_of_isClopen_of_tendsto tendsto_id hE)

/-- The mass of a clopen set is weakly continuous in the probability measure. -/
theorem continuous_measureReal_of_isClopen {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] [HasOuterApproxClosed Ω] {E : Set Ω} (hE : IsClopen E) :
    Continuous fun μ : ProbabilityMeasure Ω => (μ : Measure Ω).real E :=
  ENNReal.continuousOn_toReal.comp_continuous (continuous_measure_of_isClopen hE) fun _ =>
    measure_ne_top _ E

end MeasureTheory.ProbabilityMeasure

namespace MeasureTheory.Measure

/-- If the integrals of every bounded continuous real function against finite measures `μ i`
converge to its integral against the finite measure `ν`, then the masses `μ i E` converge to `ν E`
for every clopen set `E`. The total masses are not assumed to be `1`, or to be equal. -/
theorem tendsto_measure_of_isClopen_of_forall_integral_tendsto {Ω ι : Type*} [TopologicalSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {l : Filter ι} {μ : ι → Measure Ω} {ν : Measure Ω}
    [∀ i, IsFiniteMeasure (μ i)] [IsFiniteMeasure ν]
    (h : ∀ g : Ω →ᵇ ℝ, Tendsto (fun i ↦ ∫ x, g x ∂μ i) l (𝓝 (∫ x, g x ∂ν)))
    {E : Set Ω} (hE : IsClopen E) : Tendsto (fun i ↦ μ i E) l (𝓝 (ν E)) := by
  refine (ENNReal.tendsto_toReal_iff (fun _ ↦ measure_ne_top _ _) (measure_ne_top _ _)).1 ?_
  simpa only [BoundedContinuousFunction.indicator_apply,
    integral_indicator_one hE.1.measurableSet, measureReal_def] using h (.indicator E hE)

/-- Bundled probability laws converge weakly exactly when the bounded continuous real test
integrals of the corresponding raw measures converge. This uses no countable-generation or
nontriviality assumption on the filter.

The bundled `ProbabilityMeasure` API packages the probability condition; the raw-measure API here
keeps that condition as instance arguments and evaluates test functions against the original
measures. -/
theorem tendsto_toProbabilityMeasure_iff_forall_integral_tendsto
    {Ω ι : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    {l : Filter ι} (μ : ι → Measure Ω) (ν : Measure Ω)
    [∀ i, IsProbabilityMeasure (μ i)] [IsProbabilityMeasure ν] :
    Tendsto (fun i ↦ (μ i).toProbabilityMeasure) l (𝓝 ν.toProbabilityMeasure) ↔
      ∀ g : Ω →ᵇ ℝ, Tendsto (fun i ↦ ∫ T, g T ∂(μ i)) l (𝓝 (∫ T, g T ∂ν)) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  simp only [Measure.coe_toProbabilityMeasure]

/-- Pointwise probabilities of bundled probability laws converge exactly when the corresponding
raw `ℝ≥0∞`-valued measure values converge, along an arbitrary filter. Bundled evaluation takes
values in `ℝ≥0`, while raw measure evaluation takes values in `ℝ≥0∞`. -/
theorem tendsto_toProbabilityMeasure_apply_iff
    {Ω ι : Type*} [MeasurableSpace Ω] {l : Filter ι} (μ : ι → Measure Ω) (ν : Measure Ω)
    [∀ i, IsProbabilityMeasure (μ i)] [IsProbabilityMeasure ν] (s : Set Ω) :
    Tendsto (fun i ↦ (μ i).toProbabilityMeasure s) l (𝓝 (ν.toProbabilityMeasure s)) ↔
      Tendsto (fun i ↦ μ i s) l (𝓝 (ν s)) := by
  simpa only [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
    Measure.coe_toProbabilityMeasure] using
    (ENNReal.tendsto_coe (f := l) (m := fun i ↦ (μ i).toProbabilityMeasure s)
      (a := ν.toProbabilityMeasure s)).symm

end MeasureTheory.Measure
