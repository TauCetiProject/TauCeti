/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar
import TauCeti.Algebra.Group.Basic

/-!
# The Haar scaling factor of an automorphism

For a continuous automorphism `φ` of a locally compact group, `MeasureTheory.mulEquivHaarChar φ` is
the factor by which `φ` scales regular Haar measures. This file records how it scales measures of
preimages and images.

* For a regular Haar measure, preimages of any set under the `n`th inverse iterate of `D` scale its
  measure by `(mulEquivHaarChar D)^n` (`MeasureTheory.Measure.measure_preimage_iterate_symm`).
* For a regular Haar measure, the image of any set under `φ` has measure `mulEquivHaarChar φ` times
  its measure (`MeasureTheory.Measure.measure_image_eq_mulEquivHaarChar_mul`).
* A continuous automorphism preserves ratios of regular Haar measures of sets
  (`ContinuousMulEquiv.measure_image_div_measure_image`).
* If the image of a reference set has positive finite measure, the ratio determines the measure
  of any other image (`ContinuousMulEquiv.div_mul_measure_image`).
* The factor for the right Haar measure `m.inv` is the same as for the left Haar measure `m`
  (`MeasureTheory.mulEquivHaarChar_smul_map_inv`).
-/

public section

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal

variable {V : Type*} [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
  [LocallyCompactSpace V] [MeasurableSpace V] [BorelSpace V]
  (m : Measure V) [m.IsHaarMeasure] [m.Regular]

/-- The inverse iterate scales preimage measures by a power of the Haar factor. -/
theorem MeasureTheory.Measure.measure_preimage_iterate_symm (D : V ≃ₜ* V) (A : Set V) (n : ℕ) :
    m (D.symm^[n] ⁻¹' A) = (mulEquivHaarChar D : ℝ≥0∞) ^ n * m A := by
  rw [Set.preimage_iterate_eq]
  refine TauCeti.apply_iterate_eq_pow_mul (h := fun s ↦ m s) ?_ n A
  intro s
  have h := mulEquivHaarChar_smul_preimage m (X := D.symm ⁻¹' s) D
  rw [← preimage_comp, D.symm_comp_self, preimage_id, ENNReal.smul_def, smul_eq_mul] at h
  exact h.symm

/-- **A continuous automorphism scales measures of images by its Haar factor**:
`m (φ '' X) = mulEquivHaarChar φ * m X` for a regular Haar measure `m`. This is the case `n = 1` of
`MeasureTheory.measure_image_iterate_mulEquiv`, stated without iterates and with an additive
version. -/
@[to_additive measure_image_eq_addEquivAddHaarChar_mul
/-- **A continuous additive automorphism scales measures of images by its Haar factor**:
`m (φ '' X) = addEquivAddHaarChar φ * m X` for a regular additive Haar measure `m`. -/]
theorem MeasureTheory.Measure.measure_image_eq_mulEquivHaarChar_mul (φ : V ≃ₜ* V) (X : Set V) :
    m (φ '' X) = mulEquivHaarChar φ * m X := by
  rw [← mulEquivHaarChar_smul_preimage m (X := φ '' X) φ, preimage_image_eq _ φ.injective,
    ENNReal.smul_def, smul_eq_mul]

/-- **A continuous automorphism scales right Haar measures by its Haar factor**: the factor of `φ`
for the right Haar measure `m.inv` is the same as for the regular left Haar measure `m`. -/
@[to_additive addEquivAddHaarChar_smul_map_neg
/-- **A continuous additive automorphism scales right Haar measures by its Haar factor**: the factor
of `φ` for the right Haar measure `m.neg` is the same as for the regular left Haar measure `m`. -/]
theorem MeasureTheory.mulEquivHaarChar_smul_map_inv (φ : V ≃ₜ* V) :
    mulEquivHaarChar φ • m.inv.map φ = m.inv := by
  have hcomm : m.inv.map φ = (m.map φ).inv := by
    simp only [Measure.inv_def]
    rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
    simp [Function.comp_def]
  conv_rhs => rw [← mulEquivHaarChar_smul_map m φ]
  rw [hcomm, Measure.inv_def, Measure.inv_def, Measure.map_smul _ measurable_inv.aemeasurable]

namespace ContinuousMulEquiv

/-- A continuous automorphism preserves the ratio of the measures of two sets
for a regular Haar measure. -/
@[to_additive measure_image_div_measure_image
/-- A continuous additive automorphism preserves the ratio of the measures of two sets
for a regular additive Haar measure. -/]
theorem measure_image_div_measure_image (d : V ≃ₜ* V) (S B : Set V) :
    m (d '' S) / m (d '' B) = m S / m B := by
  rw [m.measure_image_eq_mulEquivHaarChar_mul d S, m.measure_image_eq_mulEquivHaarChar_mul d B,
    ENNReal.mul_div_mul_left _ _ (ENNReal.coe_ne_zero.mpr
      (mulEquivHaarChar_pos d).ne') ENNReal.coe_ne_top]

/-- A Haar measure ratio recovers the measure of an image from the measure
of the image of a reference set of positive finite volume. -/
@[to_additive div_mul_measure_image
/-- For an additive Haar measure, the ratio of two measures gives the measure of an image
from the measure of a reference image of positive finite volume. -/]
theorem div_mul_measure_image (d : V ≃ₜ* V) (S B : Set V)
    (h₀ : m (d '' B) ≠ 0) (ht : m (d '' B) ≠ ∞) :
    m S / m B * m (d '' B) = m (d '' S) := by
  rw [← measure_image_div_measure_image m d S B, ENNReal.div_mul_cancel h₀ ht]

end ContinuousMulEquiv
