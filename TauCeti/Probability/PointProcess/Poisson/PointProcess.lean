/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.PointMeasure.Basic
public import TauCeti.Probability.PointProcess.Poisson.Basic

import TauCeti.Probability.PointProcess.Poisson.Simplicity

/-!
# Poisson point processes

A Poisson point process is a Poisson random measure whose realizations are point measures: a map
`N : Ω → PointMeasure S` whose underlying random measure has independent Poisson counts.

## Main definitions

* `TauCeti.Probability.IsPoissonPointProcess P N Λ`: the Poisson property of
  `N : Ω → PointMeasure S`, read on the underlying measures.

## Main results

* `TauCeti.Probability.IsPoissonPointProcess.measurable`: a Poisson point process is measurable
  into the point measures.
* `TauCeti.Probability.IsPoissonPointProcess.isFiniteMeasureOnCompacts`: on an R₁ space whose
  open sets are measurable, the intensity of a Poisson point process is finite on compact sets.
* `TauCeti.Probability.IsPoissonPointProcess.ae_isSimple_iff`: for σ-finite intensity on a
  countably separated space, a Poisson point process is almost surely simple exactly when its
  intensity has no atoms.

## References

* G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press, 2018,
  Proposition 6.9, p. 49.
* F. Baccelli, B. Błaszczyszyn and M. Karray, *Random Measures, Point Processes, and Stochastic
  Geometry*, manuscript, 2024, Definition 2.1.1, p. 29, and Proposition 2.1.9, p. 32.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti.Probability

variable {Ω S : Type*} [MeasurableSpace Ω] [TopologicalSpace S] [MeasurableSpace S]
  {P : Measure Ω} {N : Ω → PointMeasure S} {Λ : Measure S}

/-- A **Poisson point process** with intensity `Λ`: a random point measure whose underlying random
measure is a Poisson random measure with intensity `Λ`. Multiple points are allowed. -/
abbrev IsPoissonPointProcess (P : Measure Ω) (N : Ω → PointMeasure S) (Λ : Measure S) : Prop :=
  IsPoissonRandomMeasure P (fun ω ↦ (N ω : Measure S)) Λ

/-- A random point measure is a Poisson point process exactly when its underlying random measure
is a Poisson random measure. -/
theorem isPoissonPointProcess_iff :
    IsPoissonPointProcess P N Λ ↔ IsPoissonRandomMeasure P (fun ω ↦ (N ω : Measure S)) Λ :=
  Iff.rfl

/-- A Poisson point process is measurable as a map into the point measures. -/
theorem IsPoissonPointProcess.measurable (h : IsPoissonPointProcess P N Λ) : Measurable N :=
  PointMeasure.measurable_iff.2 (IsPoissonRandomMeasure.measurable h)

/-- A Poisson point process with σ-finite intensity on a countably separated measurable space is
almost surely simple exactly when its intensity gives mass zero to every singleton. -/
theorem IsPoissonPointProcess.ae_isSimple_iff [MeasurableSpace.CountablySeparated S]
    [SigmaFinite Λ] (h : IsPoissonPointProcess P N Λ) :
    (∀ᵐ ω ∂P, (N ω).IsSimple) ↔ ∀ x, Λ {x} = 0 := by
  simp only [PointMeasure.isSimple_def]
  exact IsPoissonRandomMeasure.ae_forall_singleton_le_one_iff h

/-- **The intensity of a Poisson point process is finite on compact sets**: on an R₁ space whose
open sets are measurable, a compact set of infinite intensity would carry infinitely many points
almost surely, while every point measure is finite on compact sets. -/
theorem IsPoissonPointProcess.isFiniteMeasureOnCompacts [R1Space S] [OpensMeasurableSpace S]
    (h : IsPoissonPointProcess P N Λ) : IsFiniteMeasureOnCompacts Λ := by
  refine ⟨fun K hK ↦ (measure_mono subset_closure).trans_lt (lt_top_iff_ne_top.2 fun htop ↦ ?_)⟩
  have := IsPoissonRandomMeasure.isProbabilityMeasure h
  obtain ⟨ω, hω⟩ := (IsPoissonRandomMeasure.ae_eq_top h isClosed_closure.measurableSet htop).exists
  exact (hK.closure.measure_lt_top (μ := (N ω : Measure S))).ne hω

open Set in
/-- The intensity of a marked Poisson point process is finite on cylinders with compact base. -/
theorem IsPoissonRandomMeasure.measure_prod_univ_lt_top [R1Space S] [OpensMeasurableSpace S]
    {E : Type*} [MeasurableSpace E] {N : Ω → MarkedPointMeasure S E} {μ : Measure (S × E)}
    (hN : IsPoissonRandomMeasure P (fun ω ↦ (N ω : Measure (S × E))) μ) :
    ∀ K : Set S, IsCompact K → μ (K ×ˢ univ) < ∞ := by
  have h : IsPoissonPointProcess P (fun ω ↦ (N ω).ground) μ.fst := by
    simpa only [isPoissonPointProcess_iff, MarkedPointMeasure.toMeasure_ground, Measure.fst] using
      hN.map measurable_fst
  exact Measure.isFiniteMeasureOnCompacts_fst_iff.mp h.isFiniteMeasureOnCompacts

end TauCeti.Probability
