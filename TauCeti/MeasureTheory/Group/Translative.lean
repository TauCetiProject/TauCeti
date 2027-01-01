/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Group.LIntegral
import TauCeti.MeasureTheory.Measure.MeasurableHull

/-!
# Translative integral formula

For a left and right invariant s-finite measure, the measure of overlap of a set with the right
translates of a null-measurable set integrates to the product of their measures. For Euclidean
volume this is the volume case of Kiderlen, *Introduction into integral geometry and stereology*
(2013), Exercise 2.4, p. 26.
-/

public section

open Set
open scoped ENNReal

namespace MeasureTheory

variable {G : Type*} [AddGroup G] [MeasurableSpace G] [MeasurableAdd₂ G]
  (μ : Measure G) [SFinite μ] [μ.IsAddRightInvariant] {K M : Set G}

/-- Move the intersection back along the translation and replace both sets by measurable hulls. -/
private theorem measure_inter_image_add_right_eq (K : Set G) (hM : NullMeasurableSet M μ)
    (t : G) :
    μ (K ∩ (· + t) '' M) = μ ((· + t) ⁻¹' toMeasurable μ K ∩ toMeasurable μ M) := by
  have himage (s : Set G) : μ ((· + t) '' s) = μ s := by
    rw [image_add_right, measure_preimage_add_right]
  exact measure_inter_image_eq_preimage_inter_toMeasurable himage K hM
    ((measurableEmbedding_addRight t).measurableSet_image.2
      (measurableSet_toMeasurable μ M)).nullMeasurableSet

/-- The measure of overlap with a right translate is measurable in the translation parameter. -/
theorem measurable_measure_inter_image_add_right (K : Set G) (hM : NullMeasurableSet M μ) :
    Measurable fun t : G ↦ μ (K ∩ (· + t) '' M) := by
  simp_rw [measure_inter_image_add_right_eq μ K hM]
  exact measurable_measure_prodMk_left
    (((measurable_snd.add measurable_fst) (measurableSet_toMeasurable μ K)).inter
      (measurable_snd (measurableSet_toMeasurable μ M)))

variable [μ.IsAddLeftInvariant]

/-- The integral of the measure of overlap with right translates is the product of the measures. -/
theorem lintegral_measure_inter_image_add_right (K : Set G) (hM : NullMeasurableSet M μ) :
    ∫⁻ t, μ (K ∩ (· + t) '' M) ∂μ = μ K * μ M := by
  simp_rw [measure_inter_image_add_right_eq μ K hM]
  rw [lintegral_measure_preimage_add_right_inter μ (measurableSet_toMeasurable μ K)
    (measurableSet_toMeasurable μ M), measure_toMeasurable, measure_toMeasurable]

/-- For sets `K` and `M` of finite measure, `M` null-measurable, the measure of `K ∩ (M + t)` is an
integrable function of `t`. -/
theorem integrable_measureReal_inter_image_add_right (hM : NullMeasurableSet M μ)
    (hKv : μ K ≠ ∞) (hMv : μ M ≠ ∞) :
    Integrable (fun t : G ↦ μ.real (K ∩ (· + t) '' M)) μ :=
  integrable_toReal_of_lintegral_ne_top
    (measurable_measure_inter_image_add_right μ K hM).aemeasurable
    (lintegral_measure_inter_image_add_right μ K hM ▸ ENNReal.mul_ne_top hKv hMv)

/-- For a null-measurable set `M` and any set `K`, at least one of them of finite measure, the
measure of `K ∩ (M + t)` has Bochner integral `μ.real K * μ.real M` over `t`. If the other set
has infinite measure, both sides are `0`. -/
theorem integral_measureReal_inter_image_add_right (hM : NullMeasurableSet M μ)
    (hv : μ K ≠ ∞ ∨ μ M ≠ ∞) :
    ∫ t : G, μ.real (K ∩ (· + t) '' M) ∂μ = μ.real K * μ.real M := by
  have hlt (t : G) : μ (K ∩ (· + t) '' M) < ∞ := hv.elim
    (fun h ↦ (measure_mono inter_subset_left).trans_lt h.lt_top) fun h ↦
      (measure_mono inter_subset_right).trans_lt
        (by rw [image_add_right, measure_preimage_add_right]; exact h.lt_top)
  simp only [measureReal_def]
  rw [integral_toReal (measurable_measure_inter_image_add_right μ K hM).aemeasurable
    (ae_of_all _ hlt),
    lintegral_measure_inter_image_add_right μ K hM, ENNReal.toReal_mul]

end MeasureTheory
