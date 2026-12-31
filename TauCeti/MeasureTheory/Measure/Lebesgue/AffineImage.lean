/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Probability.ConditionalProbability
import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The uniform measure on an affine image

An affine bijection `f` of a finite-dimensional real normed space multiplies an additive Haar
measure `μ` by the constant `|det f.linear|`. Hence the restriction of `μ` to an image `f '' s` is
`|det f.linear|` times the image under `f` of the restriction of `μ` to `s`
(`MeasureTheory.Measure.restrict_addHaar_image_affineEquiv`). After normalization the constant
disappears: `f` sends the uniform probability measure on `s`, Mathlib's
`ProbabilityTheory.cond μ s`, to the uniform probability measure on `f '' s`
(`MeasureTheory.Measure.cond_addHaar_image_affineEquiv`). Neither statement needs `s` to be
measurable.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace MeasureTheory.Measure

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] (μ : Measure F) [μ.IsAddHaarMeasure]

/-- The restriction of an additive Haar measure to the image of a set `s` under an affine bijection
`f` is the image under `f` of its restriction to `s`, multiplied by `|det f.linear|`. -/
theorem restrict_addHaar_image_affineEquiv (f : F ≃ᵃ[ℝ] F) (s : Set F) :
    μ.restrict (f '' s) =
      ENNReal.ofReal |LinearMap.det (f.linear : F →ₗ[ℝ] F)| • (μ.restrict s).map f := by
  have hf : Measurable f := f.toAffineMap.continuous_of_finiteDimensional.measurable
  ext t ht
  rw [restrict_apply ht, ← image_preimage_inter, addHaar_image_affineEquiv, smul_apply,
    map_apply hf ht, restrict_apply (hf ht), smul_eq_mul]

/-- An affine bijection sends the uniform probability measure on a set to the uniform probability
measure on the image of the set. -/
theorem cond_addHaar_image_affineEquiv (f : F ≃ᵃ[ℝ] F) (s : Set F) :
    μ[|f '' s] = μ[|s].map f := by
  have hf : Measurable f := f.toAffineMap.continuous_of_finiteDimensional.measurable
  have hdet : ENNReal.ofReal |LinearMap.det (f.linear : F →ₗ[ℝ] F)| ≠ 0 := by
    simpa using f.linear.isUnit_det'.ne_zero
  rw [ProbabilityTheory.cond, ProbabilityTheory.cond, restrict_addHaar_image_affineEquiv,
    addHaar_image_affineEquiv, Measure.map_smul _ hf.aemeasurable, smul_smul,
    ENNReal.mul_inv (.inl hdet) (.inl ENNReal.ofReal_ne_top), mul_right_comm,
    ENNReal.inv_mul_cancel hdet ENNReal.ofReal_ne_top, one_mul]

end MeasureTheory.Measure
