/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import TauCeti.MeasureTheory.Integral.Average.Tendsto
import Mathlib.Order.Filter.ENNReal

/-!
# The volume ratio of a chart

Suppose that a probability measure has a density in local coordinates
that is continuous at the origin. The chart volume ratio is the upper limit
of the ratios of coordinate volume to probability. It is the reciprocal
of the density at the origin. Thus a density of one divided by the total
volume gives this volume as the chart volume ratio.

For an additive Haar measure, a linear change of coordinates at the origin
multiplies the chart volume ratio by the absolute determinant. This formula
requires no density hypothesis. The use of all compact neighborhoods lets
the change of coordinates alter their shape.

## References

* N. A. Shah, *Unipotent flows on homogeneous spaces*, Ph.D. thesis,
  Tata Institute of Fundamental Research, 1994, Notations 2.15 and 2.17.
-/

public section

open Filter Set Topology
open scoped ENNReal

open TauCeti

variable {E : Type*} [TopologicalSpace E]

namespace MeasureTheory

variable [MeasurableSpace E] [OpensMeasurableSpace E] [T2Space E]
  {m : Measure E} [m.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts m]
  {f : E → ℝ≥0∞} {x : E}

namespace Measure

variable {X : Type*} [MeasurableSpace X]

/-- Coordinate volume per unit of mass near a point of a chart. -/
noncomputable def chartVolumeRatio (m : Measure E) (μ : Measure X) (φ : E → X) (x : E) : ℝ≥0∞ :=
  limsup (fun s ↦ m s / μ (φ '' s)) (shrinkingCompactNhds x)

omit [OpensMeasurableSpace E] [T2Space E] in
theorem chartVolumeRatio_def (m : Measure E) (μ : Measure X) (φ : E → X) (x : E) :
    m.chartVolumeRatio μ φ x = limsup (fun s ↦ m s / μ (φ '' s)) (shrinkingCompactNhds x) := by
  rfl

/-- With a continuous local density, the chart volume ratio is its reciprocal at the center. -/
theorem chartVolumeRatio_eq_inv_of_continuousAt [LocallyCompactSpace E]
    (μ : Measure X) (φ : E → X) (hf : ContinuousAt f x)
    (h : ∀ᶠ s in shrinkingCompactNhds x, μ (φ '' s) = ∫⁻ y in s, f y ∂m) :
    m.chartVolumeRatio μ φ x = (f x)⁻¹ := by
  have ht := (hf.tendsto_setLAverage_shrinkingCompactNhds m).inv
  apply Tendsto.limsup_eq
  apply ht.congr'
  obtain ⟨U, hu, hU⟩ := eventually_shrinkingCompactNhds.mp h
  refine eventually_shrinkingCompactNhds.mpr ⟨U, hu, fun s hs hc hn ↦ ?_⟩
  dsimp only
  rw [setLAverage_eq, ENNReal.inv_div (.inl hc.measure_lt_top.ne)
    (.inl (m.measure_pos_of_mem_nhds hn).ne'), hU s hs hc hn]

end Measure
end MeasureTheory

namespace MeasureTheory.Measure

variable {V X Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [MeasurableSpace X] [MeasurableSpace Y]

/-- Changing coordinates by `T` multiplies chart volume ratio by the absolute determinant.
A measurable equivalence on the target transports both the chart and the measure. -/
theorem chartVolumeRatio_map (m : Measure V) [m.IsAddHaarMeasure] (μ : Measure X)
    (e : X ≃ᵐ Y) (T : V ≃ₗ[ℝ] V) (φ : V → X) (ψ : V → Y)
    (h : ∀ v, ψ (T v) = e (φ v)) :
    m.chartVolumeRatio (μ.map e) ψ 0 =
      ENNReal.ofReal |LinearMap.det T.toLinearMap| * m.chartVolumeRatio μ φ 0 := by
  have hm : Filter.map (image T) (shrinkingCompactNhds 0) = shrinkingCompactNhds (0 : V) :=
    (T.toContinuousLinearEquiv.toHomeomorph.map_shrinkingCompactNhds 0).trans
      (congrArg shrinkingCompactNhds T.map_zero)
  unfold chartVolumeRatio
  conv_lhs => rw [← hm]
  rw [← limsup_comp, ← ENNReal.limsup_const_mul_of_ne_top ENNReal.ofReal_ne_top]
  apply limsup_congr
  filter_upwards with s
  have he : ψ '' (T '' s) = e '' (φ '' s) := by simp only [image_image, h]
  have hv : m (T '' s) = ENNReal.ofReal |LinearMap.det T.toLinearMap| * m s :=
    m.addHaar_image_linearMap T.toLinearMap s
  simp only [Function.comp_apply, hv, he, MeasurableEquiv.map_apply,
    preimage_image_eq _ e.injective, div_eq_mul_inv, mul_assoc]

end MeasureTheory.Measure
