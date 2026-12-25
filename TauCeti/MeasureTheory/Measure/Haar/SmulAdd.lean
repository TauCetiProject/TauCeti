/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Algebra
public import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The maps `x ↦ c x + b`

The dilations and translations of a real normed space combine to the maps `x ↦ c x + b`. This file
records them as continuous maps, along which open sets pull back by
`TopologicalSpace.Opens.comap`, and shows that for `c ≠ 0` they are quasi-measure-preserving for an
additive Haar measure in finite dimension, so that statements holding almost everywhere pull back
along them.

## Main declarations

* `TauCeti.smulAddMap`: the continuous map `x ↦ c x + b`.
* `TauCeti.quasiMeasurePreserving_smulAddMap`: it is quasi-measure-preserving for `c ≠ 0`.
-/

public section

open MeasureTheory

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The continuous map `x ↦ c x + b`. -/
def smulAddMap (c : ℝ) (b : E) : C(E, E) :=
  c • ContinuousMap.id E + ContinuousMap.const E b

@[simp]
theorem smulAddMap_apply (c : ℝ) (b x : E) : smulAddMap c b x = c • x + b :=
  (rfl)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- For `c ≠ 0` the map `x ↦ c x + b` is quasi-measure-preserving for an additive Haar measure. -/
theorem quasiMeasurePreserving_smulAddMap (μ : Measure E) [μ.IsAddHaarMeasure] {c : ℝ}
    (hc : c ≠ 0) (b : E) : QuasiMeasurePreserving (smulAddMap c b) μ μ := by
  simpa only [← smulAddMap_apply, add_comm b] using Measure.quasiMeasurePreserving_add_smul μ b hc

end TauCeti
