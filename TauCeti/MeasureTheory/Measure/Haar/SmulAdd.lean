/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar
public import TauCeti.Topology.ContinuousMap.SmulAdd

/-!
# The maps `x ↦ c x + b` and Haar measure

For `c ≠ 0` the continuous map `x ↦ c x + b` (`TauCeti.smulAddMap`) of a finite-dimensional real
normed space is quasi-measure-preserving for an additive Haar measure, so that statements holding
almost everywhere pull back along it.

## Main results

* `MeasureTheory.Measure.quasiMeasurePreserving_smulAddMap`: the map `x ↦ c x + b` is
  quasi-measure-preserving for `c ≠ 0`.
-/

public section

namespace MeasureTheory.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- For `c ≠ 0` the map `x ↦ c x + b` is quasi-measure-preserving for an additive Haar measure. -/
theorem quasiMeasurePreserving_smulAddMap (μ : Measure E) [μ.IsAddHaarMeasure] {c : ℝ}
    (hc : c ≠ 0) (b : E) : QuasiMeasurePreserving (TauCeti.smulAddMap c b) μ μ := by
  simpa only [← TauCeti.smulAddMap_apply, add_comm b] using quasiMeasurePreserving_add_smul μ b hc

end MeasureTheory.Measure
