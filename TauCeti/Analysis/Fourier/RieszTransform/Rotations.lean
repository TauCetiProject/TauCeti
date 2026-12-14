/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Basic
public import TauCeti.Probability.Distributions.Uniform.Sphere.SignedInner

/-!
# The method of rotations for Riesz symbols

The Riesz symbol in direction `v` is a spherical average of directional Hilbert symbols,
with signed weight `⟪v, u⟫ / sphereAbsMean d`. The integral of the absolute weight is `‖v‖`,
so for unit `v` this representation has total variation one. These identities are the
symbol calculation behind the dimension-independent Riesz upper bound by the Hilbert norm.
They include the zero frequency and the zero-dimensional space.
The weight normalization is `TauCeti.Probability.integral_abs_inner_div_sphereAbsMean`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §5.5 (the method of rotations).
-/

public noncomputable section

open MeasureTheory Metric
open scoped RealInnerProductSpace

namespace TauCeti

open Probability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The normalized weighted directional Hilbert symbols are Bochner integrable in the
direction variable, at every frequency. -/
theorem integrable_inner_div_sphereAbsMean_smul_directionalHilbertSymbol (v ξ : E) :
    Integrable (fun u : sphere (0 : E) 1 ↦
      (⟪v, (u : E)⟫ / sphereAbsMean (Module.finrank ℝ E)) •
        rieszSymbol (1 : ℝ) ⟪ξ, (u : E)⟫) (uniformSphereMeasure E) := by
  have hw := (continuous_const.inner continuous_id).integrable_uniformSphereMeasure
    (E := E) (g := fun u ↦ ⟪v, u⟫)
  apply (hw.div_const _).smul_bdd 1
  · exact ((measurable_rieszSymbol (1 : ℝ)).comp
      (continuous_const.inner continuous_subtypeVal).measurable).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun _ ↦ by simpa using norm_rieszSymbol_le (1 : ℝ) _

/-- The unnormalized spherical average of the weighted directional Hilbert symbols. -/
theorem integral_inner_smul_directionalHilbertSymbol (v ξ : E) :
    (∫ u : sphere (0 : E) 1,
      ⟪v, (u : E)⟫ • rieszSymbol (1 : ℝ) ⟪ξ, (u : E)⟫ ∂uniformSphereMeasure E) =
      sphereAbsMean (Module.finrank ℝ E) • rieszSymbol v ξ := by
  simp_rw [rieszSymbol_real]
  simp only [one_mul, rieszSymbol_apply, Complex.real_smul]
  have heq (t s : ℝ) : (t : ℂ) * (-Complex.I * (Real.sign s : ℝ)) =
      -Complex.I * ((t * Real.sign s : ℝ) : ℂ) := by push_cast; ring
  simp_rw [heq]
  rw [integral_const_mul, integral_complex_ofReal,
    integral_inner_mul_sign_inner_uniformSphereMeasure]
  push_cast
  ring

/-- The Riesz symbol is the spherical average of directional Hilbert symbols with weight
`⟪v, u⟫ / sphereAbsMean d`. -/
theorem integral_inner_div_sphereAbsMean_smul_directionalHilbertSymbol (v ξ : E) :
    (∫ u : sphere (0 : E) 1,
      (⟪v, (u : E)⟫ / sphereAbsMean (Module.finrank ℝ E)) •
        rieszSymbol (1 : ℝ) ⟪ξ, (u : E)⟫ ∂uniformSphereMeasure E) = rieszSymbol v ξ := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · obtain rfl := Subsingleton.elim v 0
    simp
  have hm := (sphereAbsMean_pos (Module.finrank_pos (R := ℝ) (M := E))).ne'
  have heq (u : sphere (0 : E) 1) :
      (⟪v, (u : E)⟫ / sphereAbsMean (Module.finrank ℝ E)) •
          rieszSymbol (1 : ℝ) ⟪ξ, (u : E)⟫ =
      (sphereAbsMean (Module.finrank ℝ E))⁻¹ •
        (⟪v, (u : E)⟫ • rieszSymbol (1 : ℝ) ⟪ξ, (u : E)⟫) := by
    rw [smul_smul, div_eq_inv_mul]
  simp_rw [heq]
  rw [integral_smul, integral_inner_smul_directionalHilbertSymbol, inv_smul_smul₀ hm]

end TauCeti
