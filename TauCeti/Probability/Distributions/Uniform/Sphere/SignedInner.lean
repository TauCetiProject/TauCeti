/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Uniform.Sphere.AbsInner
public import TauCeti.MeasureTheory.Function.Sign
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# Signed first moments on the sphere

For a uniformly distributed unit vector `u`, the average of
`⟪v, u⟫ sign ⟪ξ, u⟫` is `sphereAbsMean d * ⟪ξ, v⟫ / ‖ξ‖`.
The sign has value zero at the origin.
This identity expresses a linear observable as an average of half-space signs;
it gives the symbol identity in the method of rotations for Riesz transforms.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §5.5 (the method of rotations).
-/

public noncomputable section

open MeasureTheory Metric
open scoped RealInnerProductSpace

namespace TauCeti.Probability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A linear observable multiplied by a half-space sign is integrable on the sphere.
The sign has value zero when its argument vanishes. -/
theorem integrable_inner_mul_sign_inner_uniformSphereMeasure (v ξ : E) :
    Integrable (fun u : sphere (0 : E) 1 ↦
      ⟪v, (u : E)⟫ * Real.sign ⟪ξ, (u : E)⟫) (uniformSphereMeasure E) := by
  have hi := (continuous_const.inner continuous_id).integrable_uniformSphereMeasure
    (E := E) (g := fun u ↦ ⟪v, u⟫)
  apply hi.mul_bdd (c := 1)
    (measurable_real_sign.comp
      (continuous_const.inner continuous_subtypeVal).measurable).aestronglyMeasurable
  filter_upwards with u
  rcases Real.sign_apply_eq ⟪ξ, (u : E)⟫ with h | h | h <;> simp [h]

/-- The signed first spherical moment in direction `ξ`, tested against `v`.
The formula includes `ξ = 0` and dimension zero. -/
theorem integral_inner_mul_sign_inner_uniformSphereMeasure (v ξ : E) :
    (∫ u : sphere (0 : E) 1,
      ⟪v, (u : E)⟫ * Real.sign ⟪ξ, (u : E)⟫ ∂uniformSphereMeasure E) =
      sphereAbsMean (Module.finrank ℝ E) * (⟪ξ, v⟫ / ‖ξ‖) := by
  by_cases hξ : ξ = 0
  · simp [hξ]
  -- Reflection in the frequency line fixes the sign and reverses the transverse component.
  let R := (ℝ ∙ ξ).reflection
  have hfix : R ξ = ξ :=
    Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self ξ)
  have hinner (u : E) : ⟪ξ, R u⟫ = ⟪ξ, u⟫ := by
    conv_lhs => rw [← hfix]
    exact R.inner_map_map ξ u
  have hprod (t : ℝ) : t * Real.sign t = |t| := by
    rcases lt_trichotomy t 0 with ht | rfl | ht <;>
      simp [Real.sign_of_neg, Real.sign_of_pos, abs_of_neg, abs_of_pos, *]
  let f : E → ℝ := fun u ↦ ⟪v, u⟫ * Real.sign ⟪ξ, u⟫
  have heq (u : E) : f (R u) =
      (2 * ⟪v, ξ⟫ / ‖ξ‖ ^ 2) * |⟪ξ, u⟫| - f u := by
    dsimp only [f]
    rw [hinner, Submodule.reflection_singleton_apply]
    simp only [inner_sub_right, two_smul, inner_add_right, real_inner_smul_right,
      RCLike.ofReal_real_eq_id, id_eq]
    calc
      _ = (2 * ⟪v, ξ⟫ / ‖ξ‖ ^ 2) *
          (⟪ξ, u⟫ * Real.sign ⟪ξ, u⟫) -
          ⟪v, u⟫ * Real.sign ⟪ξ, u⟫ := by ring
      _ = _ := by rw [hprod]
  have hi := integrable_inner_mul_sign_inner_uniformSphereMeasure v ξ
  have ha := (continuous_const.inner continuous_id).abs.integrable_uniformSphereMeasure
    (E := E) (g := fun u ↦ |⟪ξ, u⟫|)
  -- Isometry invariance reduces the signed moment to the absolute first moment.
  have h := R.integral_comp_uniformSphereMeasure f
  simp_rw [heq] at h
  rw [integral_sub (ha.const_mul _) hi, integral_const_mul,
    integral_abs_inner_uniformSphereMeasure] at h
  have hn : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.mpr hξ
  rw [real_inner_comm ξ v] at h
  have halg : (2 * ⟪ξ, v⟫ / ‖ξ‖ ^ 2) *
      (sphereAbsMean (Module.finrank ℝ E) * ‖ξ‖) =
      2 * (sphereAbsMean (Module.finrank ℝ E) * (⟪ξ, v⟫ / ‖ξ‖)) := by
    field_simp
  rw [halg] at h
  dsimp only [f] at h
  linarith

end TauCeti.Probability
