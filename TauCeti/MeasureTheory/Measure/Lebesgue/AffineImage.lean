/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Probability.ConditionalProbability
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Probability.ConditionalProbability

/-!
# Haar measure on an affine image

An affine bijection `f : F ≃ᵃ[ℝ] G` between finite-dimensional real normed spaces sends an additive
Haar measure `μ` on `F` to a positive finite multiple of any additive Haar measure `ν` on `G`
(`AffineEquiv.exists_map_addHaar_eq_smul_addHaar`). Conditioning on a set removes the constant: `f`
sends the conditioned measure `μ[|s]` to `ν[|f '' s]` (`AffineEquiv.map_cond_addHaar`). When
`0 < μ s < ∞` these are the uniform probability measures on `s` and on `f '' s`.

If `f` preserves the measure of a single set of positive finite measure, then the constant is `1`,
so `f` is measure preserving (`AffineEquiv.measurePreserving_of_addHaar_image_eq`); for `G = F` and
`ν = μ` its linear part has determinant `±1`
(`AffineEquiv.abs_det_linear_eq_one_of_addHaar_image_eq`).
None of these statements needs `s` to be measurable.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace AffineEquiv

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [MeasurableSpace G] [BorelSpace G]

/-- An affine bijection of finite-dimensional real normed spaces is a measurable embedding. -/
theorem measurableEmbedding_of_finiteDimensional (f : F ≃ᵃ[ℝ] G) : MeasurableEmbedding f :=
  f.toContinuousAffineEquiv.toHomeomorph.measurableEmbedding

/-- An affine bijection sends an additive Haar measure to a positive finite multiple of any additive
Haar measure on the target. -/
theorem exists_map_addHaar_eq_smul_addHaar (f : F ≃ᵃ[ℝ] G) (μ : Measure F) [μ.IsAddHaarMeasure]
    (ν : Measure G) [ν.IsAddHaarMeasure] : ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧ μ.map f = c • ν := by
  have : FiniteDimensional ℝ G := f.linear.finiteDimensional
  let L : F ≃L[ℝ] G := f.linear.toContinuousLinearEquiv
  have hf : ⇑f = (· + f 0) ∘ L := funext fun x ↦ by simpa [L] using f.map_vadd 0 x
  refine ⟨(μ.map L).addHaarScalarFactor ν, ?_, ENNReal.coe_ne_top, ?_⟩
  · exact ENNReal.coe_ne_zero.2 (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _).ne'
  · rw [hf, ← Measure.map_map (measurable_add_const _) L.continuous.measurable,
      map_add_right_eq_self, Measure.coe_nnreal_smul]
    exact Measure.isAddLeftInvariant_eq_smul _ _

/-- An affine bijection sends an additive Haar measure conditioned on a set to any additive Haar
measure of the target conditioned on the image of the set. For a set of positive finite measure,
these are the uniform probability measures on the set and on its image. -/
theorem map_cond_addHaar (f : F ≃ᵃ[ℝ] G) (μ : Measure F) [μ.IsAddHaarMeasure]
    (ν : Measure G) [ν.IsAddHaarMeasure] (s : Set F) : μ[|s].map f = ν[|f '' s] := by
  obtain ⟨c, hc0, hc, hmap⟩ := f.exists_map_addHaar_eq_smul_addHaar μ ν
  rw [f.measurableEmbedding_of_finiteDimensional.map_cond, hmap, cond_smul hc0 hc]

/-- An affine bijection which preserves the measure of one set of positive finite measure, for
additive Haar measures on the source and the target, is measure preserving. -/
theorem measurePreserving_of_addHaar_image_eq (f : F ≃ᵃ[ℝ] G) {μ : Measure F}
    [μ.IsAddHaarMeasure] {ν : Measure G} [ν.IsAddHaarMeasure] {s : Set F} (h0 : μ s ≠ 0)
    (htop : μ s ≠ ∞) (hs : ν (f '' s) = μ s) : MeasurePreserving f μ ν := by
  have hf := f.measurableEmbedding_of_finiteDimensional
  obtain ⟨c, -, -, hmap⟩ := f.exists_map_addHaar_eq_smul_addHaar μ ν
  have hc : μ s = c * μ s := by
    simpa [hf.map_apply, preimage_image_eq s f.injective, hs] using congr($hmap (f '' s))
  have hc1 : c = 1 := (ENNReal.mul_eq_right h0 htop).1 hc.symm
  exact ⟨hf.measurable, by rw [hmap, hc1, one_smul]⟩

/-- An affine bijection of a space to itself which preserves the additive Haar measure of one set
of positive finite measure has a linear part of determinant `±1`. -/
theorem abs_det_linear_eq_one_of_addHaar_image_eq (f : F ≃ᵃ[ℝ] F) {μ : Measure F}
    [μ.IsAddHaarMeasure] {s : Set F} (h0 : μ s ≠ 0) (htop : μ s ≠ ∞) (hs : μ (f '' s) = μ s) :
    |LinearMap.det (f.linear : F →ₗ[ℝ] F)| = 1 := by
  rwa [Measure.addHaar_image_affineEquiv, ENNReal.mul_eq_right h0 htop, ENNReal.ofReal_eq_one] at hs

end AffineEquiv
