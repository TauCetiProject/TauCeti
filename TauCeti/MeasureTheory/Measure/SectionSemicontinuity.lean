/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.Lebesgue.Semicontinuity
public import Mathlib.MeasureTheory.Measure.Real

/-!
# Semicontinuity of the measures of sections

For a family of maps `f x : Y → Z` continuous in the parameter and measurable in the
integration variable, the measure of the inverse image of an open set is lower
semicontinuous in `x`. For a finite measure, the measure of a closed set is upper
semicontinuous. These facts apply in particular to translated sections of open and
closed subsets of a product or a vector space.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace MeasureTheory.Measure

variable {X Y Z : Type*} [TopologicalSpace X] [FirstCountableTopology X]
  [MeasurableSpace Y] [TopologicalSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
  (μ : Measure Y) {f : X → Y → Z}

/-- The measure of an open set under a separately continuous and measurable family of maps
is lower semicontinuous in the parameter. No finiteness of the measure is required. -/
theorem lowerSemicontinuous_measure_preimage (hf : ∀ y, Continuous (fun x ↦ f x y))
    (hm : ∀ x, Measurable (f x)) {U : Set Z} (hU : IsOpen U) :
    LowerSemicontinuous (fun x ↦ μ (f x ⁻¹' U)) := by
  have h (x : X) : μ (f x ⁻¹' U) = ∫⁻ y, U.indicator (fun _ ↦ (1 : ℝ≥0∞)) (f x y) ∂μ := by
    simp_rw [← indicator_comp_right]
    rw [lintegral_indicator (hm x hU.measurableSet)]
    simp
  simp_rw [h]
  intro x
  exact TauCeti.lowerSemicontinuousAt_lintegral
    (fun z ↦ ((measurable_const.indicator hU.measurableSet).comp (hm z)).aemeasurable)
    (Eventually.of_forall fun y ↦
      ((hU.lowerSemicontinuous_indicator (show (0 : ℝ≥0∞) ≤ 1 from zero_le_one)).comp
        (hf y)) x)

/-- For a finite measure, the real measure of an open inverse image is lower semicontinuous
in a separately continuous and measurable parameterized family. -/
theorem lowerSemicontinuous_measureReal_preimage [IsFiniteMeasure μ]
    (hf : ∀ y, Continuous (fun x ↦ f x y)) (hm : ∀ x, Measurable (f x))
    {U : Set Z} (hU : IsOpen U) :
    LowerSemicontinuous (fun x ↦ μ.real (f x ⁻¹' U)) := by
  intro x a ha
  by_cases ha₀ : a < 0
  · exact Eventually.of_forall fun z ↦ ha₀.trans_le measureReal_nonneg
  · have ha' : ENNReal.ofReal a < μ (f x ⁻¹' U) :=
      (ENNReal.ofReal_lt_iff_lt_toReal (le_of_not_gt ha₀) (measure_ne_top _ _)).2 ha
    exact ((μ.lowerSemicontinuous_measure_preimage hf hm hU) x _ ha').mono fun z hz ↦
      (ENNReal.ofReal_lt_iff_lt_toReal (le_of_not_gt ha₀) (measure_ne_top _ _)).1 hz

/-- For a finite measure, the real measure of a closed inverse image is upper semicontinuous
in a separately continuous and measurable parameterized family. -/
theorem upperSemicontinuous_measureReal_preimage [IsFiniteMeasure μ]
    (hf : ∀ y, Continuous (fun x ↦ f x y)) (hm : ∀ x, Measurable (f x))
    {C : Set Z} (hC : IsClosed C) :
    UpperSemicontinuous (fun x ↦ μ.real (f x ⁻¹' C)) := by
  have h := (μ.lowerSemicontinuous_measureReal_preimage hf hm hC.isOpen_compl).neg
  have heq (x : X) : μ.real (f x ⁻¹' C) = μ.real univ + -(μ.real (f x ⁻¹' Cᶜ)) := by
    rw [preimage_compl, measureReal_compl (hm x hC.measurableSet)]
    ring
  simp_rw [heq]
  exact upperSemicontinuous_const.add h

end MeasureTheory.Measure
