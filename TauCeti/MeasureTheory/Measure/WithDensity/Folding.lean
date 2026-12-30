/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Change of variables along an even function

An even function `φ` on `ℝ` that is injective on `s` takes every value on `s ∪ -s` twice. The image
of Lebesgue measure on `s` and `-s`, weighted by `|φ'| f(φ)`, is therefore Lebesgue measure on
`φ(s)` weighted by `2 f`. For `φ x = x²` this describes the image of an even weight under squaring.

## Main results

* `TauCeti.MeasureTheory.map_withDensity_abs_deriv_mul_add_neg`: the change of variables, for an
  arbitrary weight `f`.
-/

public section

open MeasureTheory Set
open scoped ENNReal Pointwise

namespace TauCeti.MeasureTheory

/-- **Folding change of variables.** Let `φ` be injective on a measurable set `s`, with
`φ (-x) = φ x` for `x ∈ s`, and differentiable on `s` and on `-s` with derivative `φ'`. Then the
image under `φ` of Lebesgue measure on `s` plus that on `-s`, weighted by `|φ' x| * f (φ x)`, is
Lebesgue measure on `φ '' s` weighted by `2 * f`. The weight `f` is arbitrary; no measurability of
it is required. -/
theorem map_withDensity_abs_deriv_mul_add_neg {s : Set ℝ} (hs : MeasurableSet s) {φ φ' : ℝ → ℝ}
    (heven : ∀ x ∈ s, φ (-x) = φ x) (hφ' : ∀ x ∈ s, HasDerivWithinAt φ (φ' x) s x)
    (hφ'neg : ∀ x ∈ -s, HasDerivWithinAt φ (φ' x) (-s) x) (hinj : InjOn φ s) (f : ℝ → ℝ≥0∞) :
    ((volume.restrict s + volume.restrict (-s)).withDensity
        fun x ↦ ENNReal.ofReal |φ' x| * f (φ x)).map φ =
      (volume.restrict (φ '' s)).withDensity fun t ↦ 2 * f t := by
  have heven' (x) (hx : x ∈ -s) : φ (-x) = φ x := by simpa using (heven (-x) hx).symm
  have hinj' : InjOn φ (-s) := fun x hx y hy h ↦
    neg_injective (hinj hx hy (by rw [heven' x hx, heven' y hy, h]))
  have himage : φ '' (-s) = φ '' s := by
    rw [← image_neg_eq_neg, image_image]
    exact image_congr heven
  have hmeas {t : Set ℝ} (ht : MeasurableSet t) (h : ∀ x ∈ t, HasDerivWithinAt φ (φ' x) t x) :
      AEMeasurable φ ((volume.restrict t).withDensity
        fun x ↦ ENNReal.ofReal |φ' x| * f (φ x)) :=
    (ContinuousOn.aemeasurable (fun x hx ↦ (h x hx).continuousWithinAt) ht).mono_ac
      (withDensity_absolutelyContinuous _ _)
  rw [withDensity_add_measure, AEMeasurable.map_add₀ (hmeas hs hφ') (hmeas hs.neg hφ'neg),
    map_withDensity_abs_deriv_mul hs hφ' hinj, map_withDensity_abs_deriv_mul hs.neg hφ'neg hinj',
    himage, ← two_smul ℝ≥0∞, ← withDensity_smul' _ _ (by simp)]
  simp only [Pi.smul_def, smul_eq_mul]

end TauCeti.MeasureTheory
