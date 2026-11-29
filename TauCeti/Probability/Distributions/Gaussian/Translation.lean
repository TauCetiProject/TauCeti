/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Distributions.Gaussian.OrthogonalSplitting

/-!
# Translates of the standard Gaussian measure

On a finite-dimensional real inner product space `E`, the translate of `γ = stdGaussian E` by a
vector `δ` is absolutely continuous with respect to `γ`, with density
`z ↦ exp (⟪z, δ⟫ - ‖δ‖² / 2)`. This is the finite-dimensional case of the Cameron–Martin
theorem. In integral form, `∫ g (z + δ) dγ(z) = ∫ exp (⟪z, δ⟫ - ‖δ‖² / 2) * g z dγ(z)` for every
real function `g`, so a mean under a translated Gaussian can be compared with the mean under `γ`
pointwise in the density.

Along a unit vector `u`, translating by `δ` moves the coordinate `⟪z, u⟫` by `⟪δ, u⟫`, so the
translated closed half-space `{z | ⟪z + δ, u⟫ ≤ t}` has Gaussian measure `Φ (t - ⟪δ, u⟫)`.

## Main results

* `TauCeti.Probability.map_add_right_stdGaussian_eq_withDensity`: the translate of `γ` by `δ` is
  `γ` weighted by `exp (⟪z, δ⟫ - ‖δ‖² / 2)`.
* `TauCeti.Probability.integral_add_right_stdGaussian`: the integral form of this identity.
* `TauCeti.Probability.measureReal_stdGaussian_setOf_inner_add_le`: the Gaussian measure of a
  translated closed half-space.

## References

* R. H. Cameron and W. T. Martin, *Transformations of Wiener integrals under translations*,
  Ann. of Math. 45 (1944), 386–396.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal RealInnerProductSpace

namespace TauCeti.Probability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Cameron–Martin formula in finite dimension.** The translate of the standard Gaussian by
`δ` is the standard Gaussian weighted by `exp (⟪z, δ⟫ - ‖δ‖² / 2)`. -/
theorem map_add_right_stdGaussian_eq_withDensity (δ : E) :
    (stdGaussian E).map (· + δ) =
      (stdGaussian E).withDensity fun z => ENNReal.ofReal (exp (⟪z, δ⟫ - ‖δ‖ ^ 2 / 2)) := by
  set C : ℝ := (2 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2)
  have hφ : Measurable fun x : E => ENNReal.ofReal (C * exp (-‖x‖ ^ 2 / 2)) := by fun_prop
  have hr : Measurable fun z : E => ENNReal.ofReal (exp (⟪z, δ⟫ - ‖δ‖ ^ 2 / 2)) := by fun_prop
  have hmap := (MeasurableEquiv.addRight δ).map_withDensity volume
    fun x : E => ENNReal.ofReal (C * exp (-‖x‖ ^ 2 / 2))
  rw [MeasurableEquiv.coe_addRight, map_add_right_eq_self (volume : Measure E) δ] at hmap
  rw [stdGaussian_eq_withDensity_norm E, hmap, ← withDensity_mul volume hφ hr]
  refine withDensity_congr_ae (.of_forall fun y => ?_)
  simp only [MeasurableEquiv.symm_addRight, MeasurableEquiv.coe_addRight, Pi.mul_apply,
    ← sub_eq_add_neg]
  rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← exp_add, norm_sub_sq_real]
  congr 3
  ring

/-- **Cameron–Martin formula in finite dimension, integral form.** For every real function `g`,
the mean of `g` under the standard Gaussian translated by `δ` is the mean of `g` weighted by
`exp (⟪z, δ⟫ - ‖δ‖² / 2)`. No measurability or integrability of `g` is needed. -/
theorem integral_add_right_stdGaussian (g : E → ℝ) (δ : E) :
    ∫ z, g (z + δ) ∂stdGaussian E =
      ∫ z, exp (⟪z, δ⟫ - ‖δ‖ ^ 2 / 2) * g z ∂stdGaussian E := by
  have hmap := (MeasurableEquiv.addRight δ).measurableEmbedding.integral_map
    (μ := stdGaussian E) g
  rw [MeasurableEquiv.coe_addRight] at hmap
  rw [← hmap, map_add_right_stdGaussian_eq_withDensity,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp [ENNReal.toReal_ofReal (exp_nonneg _)]

/-- The Cameron–Martin density `exp (⟪z, δ⟫ - ‖δ‖² / 2)` is integrable for the standard
Gaussian. -/
theorem integrable_exp_inner_sub_stdGaussian (δ : E) :
    Integrable (fun z => exp (⟪z, δ⟫ - ‖δ‖ ^ 2 / 2)) (stdGaussian E) := by
  have h : Integrable (fun _ : E => (1 : ℝ)) ((stdGaussian E).map (· + δ)) := integrable_const _
  rw [map_add_right_stdGaussian_eq_withDensity,
    integrable_withDensity_iff (by fun_prop) (.of_forall fun _ => ENNReal.ofReal_lt_top)] at h
  simpa [ENNReal.toReal_ofReal (exp_nonneg _)] using h

/-- **Gaussian measure of a translated closed half-space.** For a unit vector `u`, the set of
`z` with `⟪z + δ, u⟫ ≤ t` has standard Gaussian measure `Φ (t - ⟪δ, u⟫)`. -/
theorem measureReal_stdGaussian_setOf_inner_add_le {u : E} (hu : ‖u‖ = 1) (δ : E) (t : ℝ) :
    (stdGaussian E).real {z | ⟪z + δ, u⟫ ≤ t} = cdf (gaussianReal 0 1) (t - ⟪δ, u⟫) := by
  rw [← measureReal_stdGaussian_setOf_inner_le hu]
  congr 1
  ext z
  simp [inner_add_left, le_sub_iff_add_le]

end TauCeti.Probability
