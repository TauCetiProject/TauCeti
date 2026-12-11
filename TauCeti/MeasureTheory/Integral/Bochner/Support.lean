/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Topology.Maps.Basic

/-!
# Positive integrals over fibers of closed maps

A continuous integrable function that is nonnegative almost everywhere has positive integral
if it is positive on the whole fiber over a point in the support of a closed pushforward.
Closedness extends positivity to all fibers over an open neighborhood of that point.

## References

* Riccardo Brasca, *ColdingMinicozziTheory*,
  [staged Grassmann-bundle barrier](https://github.com/riccardobrasca/ColdingMinicozziTheory/blob/25b939dc/ForTauCeti/Geometry/MeasureTheory/Varifold/BarrierBundle.lean).
  The integral test here generalizes the bundle-specific test in that formalization.
-/

public section

open MeasureTheory Set Topology

namespace TauCeti

/-- A continuous integrable function that is nonnegative almost everywhere has positive integral
if it is positive on every point of the fiber over a point in the support of a measurable closed
pushforward. -/
theorem integral_pos_of_mem_support_map {X Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {μ : Measure X} {f : X → Y}
    (hf : Measurable f) (hfc : IsClosedMap f) {D : X → ℝ}
    (hD : Continuous D) (hi : Integrable D μ) (hn : 0 ≤ᵐ[μ] D)
    {a : Y} (ha : a ∈ (μ.map f).support) (hp : ∀ x, f x = a → 0 < D x) :
    0 < ∫ x, D x ∂μ := by
  let U := kernImage f {x | 0 < D x}
  have hU : IsOpen U := isClosedMap_iff_kernImage.mp hfc (isOpen_lt continuous_const hD)
  have haU : a ∈ U := fun _ hx ↦ hp _ hx
  have hmass : 0 < μ (f ⁻¹' U) := by
    have h := ((Measure.mem_support_iff_forall a).1 ha) U (hU.mem_nhds haU)
    rwa [Measure.map_apply hf hU.measurableSet] at h
  have hsub : f ⁻¹' U ⊆ Function.support D :=
    fun _ hx ↦ (subset_kernImage_iff.mp subset_rfl hx).ne'
  exact (integral_pos_iff_support_of_nonneg_ae hn hi).2
    (hmass.trans_le (measure_mono hsub))

end TauCeti
