/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Probability.ConditionalProbability
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Probability.ConditionalProbability

/-!
# Affine images of restricted and uniform Haar measures

Let `T` be an affine bijection between finite-dimensional real normed spaces with additive Haar
measures `μ` and `ν`. The image of `μ` under `T` is a positive multiple of `ν`. This factor
disappears in the uniform probability measure `μ[|s] = (μ s)⁻¹ • μ.restrict s`: `T` carries the
uniform measure of `s` to the uniform measure of `T '' s`
(`MeasureTheory.Measure.map_cond_affineEquiv`). Hence, when `ν (T '' s) = μ s` is finite, `T`
carries `μ.restrict s` to `ν.restrict (T '' s)`
(`MeasureTheory.Measure.map_restrict_affineEquiv_of_measure_image_eq`). Neither statement needs `s`
to be measurable. Isotropic position of convex bodies is transported along these identities from
isotropic position of probability measures.
-/

public section

open ProbabilityTheory
open scoped ENNReal

namespace MeasureTheory.Measure

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [MeasurableSpace F] [BorelSpace F] (μ : Measure E) [μ.IsAddHaarMeasure]
  (ν : Measure F) [ν.IsAddHaarMeasure]

/-- **Affine images of uniform measures.** An affine bijection `T` carries the uniform probability
measure `μ[|s]` of a set `s` to the uniform probability measure `ν[|T '' s]` of its image, for
additive Haar measures `μ` and `ν` on the source and the target. No measurability of `s` is
required. -/
theorem map_cond_affineEquiv (T : E ≃ᵃ[ℝ] F) (s : Set E) : (μ[|s]).map T = ν[|T '' s] := by
  have : FiniteDimensional ℝ F := T.linear.finiteDimensional
  have hT : MeasurableEmbedding T :=
    T.continuous_of_finiteDimensional.measurableEmbedding T.injective
  -- `T` is a linear equivalence followed by a translation, so `μ.map T` is a Haar measure.
  have hfun : ⇑T = (· + T 0) ∘ T.linear.toContinuousLinearEquiv := by
    funext x
    simpa using T.map_vadd 0 x
  have hHaar : (μ.map T).IsAddHaarMeasure := by
    have := T.linear.toContinuousLinearEquiv.isAddHaarMeasure_map μ
    rw [hfun, ← map_map (measurable_add_const _)
      T.linear.toContinuousLinearEquiv.continuous.measurable]
    infer_instance
  rw [hT.map_cond, isAddLeftInvariant_eq_smul (μ.map T) ν]
  exact cond_smul (ENNReal.coe_ne_zero.2 (addHaarScalarFactor_pos_of_isAddHaarMeasure _ _).ne')
    ENNReal.coe_ne_top ν _

/-- An affine bijection `T` that preserves the finite measure of a set `s`, for additive Haar
measures `μ` and `ν` on the source and the target, carries `μ.restrict s` to `ν.restrict (T '' s)`.
No measurability of `s` is required. -/
theorem map_restrict_affineEquiv_of_measure_image_eq {T : E ≃ᵃ[ℝ] F} {s : Set E}
    (hs : μ s ≠ ∞) (h : ν (T '' s) = μ s) : (μ.restrict s).map T = ν.restrict (T '' s) := by
  rw [← measure_smul_cond hs,
    Measure.map_smul _ T.continuous_of_finiteDimensional.aemeasurable,
    map_cond_affineEquiv μ ν, ← h, measure_smul_cond (h ▸ hs)]

end MeasureTheory.Measure
