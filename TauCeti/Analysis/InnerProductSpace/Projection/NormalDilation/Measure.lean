/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import TauCeti.Analysis.InnerProductSpace.Projection.NormalDilation

/-!
# Haar measure and normal dilations

The normal dilation `Submodule.normalDilation V t` multiplies the additive Haar measure of every
set by `|t| ^ dim V`. Across a nonzero vector, this factor is `|t| ^ (dim E - 1)`.

## Main results

* `Submodule.addHaar_image_normalDilation`, `Submodule.addHaar_preimage_normalDilation`: the Haar
  measure of images and preimages under a normal dilation.
* `Submodule.addHaar_image_normalDilation_orthogonal_span_singleton`,
  `Submodule.addHaar_preimage_normalDilation_orthogonal_span_singleton`: the additive Haar
  measure across a nonzero vector.
-/

public section

noncomputable section

namespace Submodule

open MeasureTheory Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The normal dilation by `t` along `V` multiplies the additive Haar measure of every set by
`|t ^ dim V|`. -/
theorem addHaar_image_normalDilation (V : Submodule ℝ E) (μ : Measure E) [μ.IsAddHaarMeasure]
    (t : ℝ) (s : Set E) :
    μ (V.normalDilation t '' s) = ENNReal.ofReal |t ^ finrank ℝ V| * μ s := by
  rw [Measure.addHaar_image_continuousLinearMap μ (V.normalDilation t) s, V.det_normalDilation]

/-- The preimage under the normal dilation by `t ≠ 0` along `V` multiplies the additive Haar
measure of every set by `|t ^ dim V|⁻¹`. -/
theorem addHaar_preimage_normalDilation (V : Submodule ℝ E) (μ : Measure E) [μ.IsAddHaarMeasure]
    {t : ℝ} (ht : t ≠ 0) (s : Set E) :
    μ (V.normalDilation t ⁻¹' s) = ENNReal.ofReal |t ^ finrank ℝ V|⁻¹ * μ s := by
  have hdet : LinearMap.det (V.normalDilation t : E →ₗ[ℝ] E) ≠ 0 := by
    rw [V.det_normalDilation]
    exact pow_ne_zero _ ht
  rw [Measure.addHaar_preimage_continuousLinearMap μ hdet, V.det_normalDilation, abs_inv]

/-- The normal dilation by `δ > 0` across a nonzero vector `e` multiplies the additive Haar
measure of every set by `δ ^ (dim E - 1)`. -/
theorem addHaar_image_normalDilation_orthogonal_span_singleton (μ : Measure E)
    [μ.IsAddHaarMeasure] {e : E} (he : e ≠ 0) {δ : ℝ} (hδ : 0 < δ) (s : Set E) :
    μ ((ℝ ∙ e)ᗮ.normalDilation δ '' s) =
      ENNReal.ofReal (δ ^ (finrank ℝ E - 1)) * μ s := by
  have := addHaar_image_normalDilation (ℝ ∙ e)ᗮ μ δ s
  rwa [← det_normalDilation, det_normalDilation_orthogonal_span_singleton he,
    abs_of_pos (by positivity)] at this

/-- The preimage under the normal dilation by `δ > 0` across a nonzero vector `e` multiplies the
additive Haar measure of every set by `(δ ^ (dim E - 1))⁻¹`. -/
theorem addHaar_preimage_normalDilation_orthogonal_span_singleton (μ : Measure E)
    [μ.IsAddHaarMeasure] {e : E} (he : e ≠ 0) {δ : ℝ} (hδ : 0 < δ) (s : Set E) :
    μ ((ℝ ∙ e)ᗮ.normalDilation δ ⁻¹' s) =
      ENNReal.ofReal (δ ^ (finrank ℝ E - 1))⁻¹ * μ s := by
  have := addHaar_preimage_normalDilation (ℝ ∙ e)ᗮ μ hδ.ne' s
  rwa [← det_normalDilation, det_normalDilation_orthogonal_span_singleton he,
    abs_of_pos (by positivity)] at this

end Submodule
