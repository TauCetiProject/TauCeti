/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.W1p
import TauCeti.Analysis.BoundedVariation.OneDimensional.Interval
import TauCeti.Analysis.BoundedVariation.Real

/-!
# The indicator of an interval is in `BV(ℝ)` but not in `W^{1,1}(ℝ)`

On the line, the indicator `1_{(0,1)}` is integrable with total variation `2`, so it lies in
`BV(ℝ)` (`memBV_indicator_Ioo`). Its variation measure `δ₀ + δ₁`
(`TauCeti.Real.variationMeasure_indicator_Ioo`) charges the Lebesgue-null set `{0}`, so it is not
absolutely continuous with respect to Lebesgue measure. By the characterization
`TauCeti.BV.mem_range_toBVL_iff` of the image of `W^{1,1}` in `BV`, the indicator is therefore not
the image of any element of `W^{1,1}(ℝ)` (`indicator_Ioo_notMem_range_toBVL`): `W1p.toBVL` is an
injection that is not onto.
-/

public section

open MeasureTheory Set TopologicalSpace

namespace TauCeti.Examples.IntervalIndicatorNotW11

/-- The indicator of `(0, 1)` is integrable on `ℝ` with total variation `2`, hence in `BV(ℝ)`. -/
theorem memBV_indicator_Ioo : MemBV volume (⊤ : Opens ℝ) ((Ioo (0 : ℝ) 1).indicator 1) := by
  refine memBV_iff.2 ⟨?_, ?_⟩
  · exact ((integrable_indicator_iff measurableSet_Ioo).2 (integrableOn_const (C := (1 : ℝ))
      (by simp))).integrableOn
  · rw [← perimeter_def, Real.perimeter_Ioo zero_lt_one]
    exact ENNReal.ofNat_lt_top

/-- The indicator of `(0, 1)`, as an element of `BV(ℝ)`, is not the image of any element of
`W^{1,1}(ℝ)`: its variation measure has atoms at the endpoints. -/
theorem indicator_Ioo_notMem_range_toBVL :
    BV.ofFunction _ memBV_indicator_Ioo ∉
      range (W1p.toBVL : W1p volume (⊤ : Opens ℝ) 1 →L[ℝ] BV volume ⊤) := by
  rw [BV.mem_range_toBVL_iff, variationMeasure_congr_ae (BV.coeFn_ofFunction _ _),
    Real.variationMeasure_indicator_Ioo zero_lt_one]
  intro h
  let o : (⊤ : Opens ℝ) := ⟨0, mem_univ 0⟩
  have hnull : volume.comap ((↑) : (⊤ : Opens ℝ) → ℝ) {o} = 0 :=
    ((MeasurableEmbedding.subtypeVal (⊤ : Opens ℝ).isOpen.measurableSet).comap_apply
      volume {o}).trans (by rw [image_singleton, Real.volume_singleton])
  have := h hnull
  simp [o] at this

end TauCeti.Examples.IntervalIndicatorNotW11
