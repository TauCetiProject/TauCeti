/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Probability.ConditionalProbability
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Probability.ConditionalProbability

/-!
# Affine images of restricted and uniform Haar measures

Let `μ` be an additive Haar measure on a finite-dimensional real normed space and `T` an affine
bijection with linear part of determinant `det T`. Then `μ.map T = |det T|⁻¹ • μ`
(`MeasureTheory.Measure.map_affineEquiv_addHaar_eq_smul`, the affine-equivalence form of
`MeasureTheory.Measure.map_affine_addHaar_eq_smul`), so the image of the restriction of `μ` to a set
`s` is `|det T|⁻¹ • μ.restrict (T '' s)` (`MeasureTheory.Measure.map_restrict_affineEquiv`). The
factor disappears in the uniform probability measure `μ[|s] = (μ s)⁻¹ • μ.restrict s`: an affine
bijection carries the uniform measure of `s` to the uniform measure of `T '' s`
(`MeasureTheory.Measure.map_cond_affineEquiv`). Neither statement needs `s` to be measurable. When
`|det T| = 1`, `T` carries `μ.restrict s` to `μ.restrict (T '' s)`
(`MeasureTheory.Measure.map_restrict_affineEquiv_of_abs_det_eq_one`). Isotropic position of
convex bodies is transported along these identities from isotropic position of probability
measures.
-/

public section

open ProbabilityTheory
open scoped ENNReal

namespace MeasureTheory.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- The image of an additive Haar measure under an affine bijection `T` is the measure scaled by
`|det T|⁻¹`, where `det T` is the determinant of the linear part. -/
theorem map_affineEquiv_addHaar_eq_smul (T : E ≃ᵃ[ℝ] E) :
    μ.map T = ENNReal.ofReal |(LinearMap.det (T.linear : E →ₗ[ℝ] E))⁻¹| • μ := by
  have hfun : ⇑T = fun x ↦ T 0 + T.linear.toContinuousLinearEquiv x := by
    funext x
    simpa [add_comm] using T.map_vadd 0 x
  rw [hfun]
  simpa only [LinearEquiv.coe_toContinuousLinearEquiv] using
    map_affine_addHaar_eq_smul μ T.linear.toContinuousLinearEquiv (T 0)

/-- The image under an affine bijection `T` of an additive Haar measure restricted to `s` is the
measure restricted to `T '' s`, scaled by `|det T|⁻¹`, where `det T` is the determinant of the
linear part. No measurability of `s` is required. -/
theorem map_restrict_affineEquiv (T : E ≃ᵃ[ℝ] E) (s : Set E) :
    (μ.restrict s).map T =
      ENNReal.ofReal |(LinearMap.det (T.linear : E →ₗ[ℝ] E))⁻¹| • μ.restrict (T '' s) := by
  have hT : MeasurableEmbedding T :=
    T.continuous_of_finiteDimensional.measurableEmbedding T.injective
  rw [← restrict_smul, ← map_affineEquiv_addHaar_eq_smul, hT.restrict_map,
    T.injective.preimage_image]

/-- An affine bijection with linear part of determinant `±1` carries the restriction of an additive
Haar measure to `s` to its restriction to `T '' s`. -/
theorem map_restrict_affineEquiv_of_abs_det_eq_one {T : E ≃ᵃ[ℝ] E}
    (hT : |LinearMap.det (T.linear : E →ₗ[ℝ] E)| = 1) (s : Set E) :
    (μ.restrict s).map T = μ.restrict (T '' s) := by
  rw [map_restrict_affineEquiv, abs_inv, hT, inv_one, ENNReal.ofReal_one, one_smul]

/-- **Affine images of uniform measures.** An affine bijection `T` carries the uniform probability
measure `μ[|s]` of a set `s`, for an additive Haar measure `μ`, to the uniform probability measure
`μ[|T '' s]` of its image. No measurability of `s` is required. -/
theorem map_cond_affineEquiv (T : E ≃ᵃ[ℝ] E) (s : Set E) : (μ[|s]).map T = μ[|T '' s] := by
  have hT : MeasurableEmbedding T :=
    T.continuous_of_finiteDimensional.measurableEmbedding T.injective
  have hd : ENNReal.ofReal |(LinearMap.det (T.linear : E →ₗ[ℝ] E))⁻¹| ≠ 0 := by
    simpa using T.linear.isUnit_det'.ne_zero
  rw [hT.map_cond, map_affineEquiv_addHaar_eq_smul, cond_smul hd ENNReal.ofReal_ne_top]

end MeasureTheory.Measure
