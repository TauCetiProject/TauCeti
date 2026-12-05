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

The mass of a clopen set is weakly continuous in the probability measure, with values in `ℝ≥0∞`
(`MeasureTheory.ProbabilityMeasure.continuous_measure_of_isClopen`) and in `ℝ`
(`MeasureTheory.ProbabilityMeasure.continuous_measureReal_of_isClopen`). The mass of an open set
is weakly lower semicontinuous
(`MeasureTheory.ProbabilityMeasure.lowerSemicontinuous_measure_of_isOpen`).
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
  · exact (continuous_pi continuous_integral_boundedContinuousFunction).continuousAt.le_comap
  · exact tendsto_iff_forall_integral_tendsto.2 fun f ↦
      ((continuous_apply f).tendsto (fun g : X →ᵇ ℝ ↦ ∫ x, g x ∂(ν : Measure X))).comp
        tendsto_comap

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

/-- The mass of an open set, as a value in `ℝ≥0∞`, is weakly lower semicontinuous in the
probability measure. -/
theorem lowerSemicontinuous_measure_of_isOpen {Ω : Type*} [TopologicalSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] [HasOuterApproxClosed Ω] {G : Set Ω}
    (hG : IsOpen G) : LowerSemicontinuous fun μ : ProbabilityMeasure Ω => (μ : Measure Ω) G :=
  lowerSemicontinuous_iff_le_liminf.2 fun _ => le_liminf_measure_open_of_tendsto tendsto_id hG

end MeasureTheory.ProbabilityMeasure
