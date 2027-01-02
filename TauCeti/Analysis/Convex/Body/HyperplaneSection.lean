/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Body
public import TauCeti.Geometry.Euclidean.Volume.HyperplaneSection
import TauCeti.Analysis.Convex.Integral

/-!
# Central hyperplane sections of convex bodies

Let `K` be a convex body with nonempty interior and barycenter `0` in a real inner product space of
finite dimension `n`, and let `θ` be a unit vector. Since the barycenter is an interior point, the
volume `t ↦ μHE[n - 1] (K ∩ {x | ⟪x, θ⟫ = t})` of the sections orthogonal to `θ` is continuous at
`0`. If `X` is uniformly distributed on `K` and `volume K = 1`, this function is a density of
`⟪X, θ⟫` (`MeasureTheory.pdf.IsUniform.hasLaw_inner`), and it is log-concave
(`Convex.logConcave_euclideanHausdorffMeasure_inter_setOf_inner_eq`). So the volume of the central
section `K ∩ θ^⊥` is the value at `0` of the density of `⟪X, θ⟫`, whichever density continuous at
`0` is chosen. This turns bounds for one-dimensional log-concave densities into bounds for the
volumes of central sections, as in Hensley's theorem.

## Main results

* `ConvexBody.continuousAt_zero_euclideanHausdorffMeasure_inter_setOf_inner_eq`: the section
  function of a convex body with barycenter `0` is continuous at `0`.
* `ConvexBody.euclideanHausdorffMeasure_inter_setOf_inner_eq_zero_of_hasLaw_inner`: for a convex
  body of volume `1` with barycenter `0`, the volume of the central section orthogonal to `θ` is the
  value at `0` of the density of `⟪X, θ⟫`.

## References

* D. Hensley, *Slicing convex bodies—bounds for slice area in terms of the body's covariance*,
  Proc. Amer. Math. Soc. **79** (1980), 619–625.
* S. Brazitikos, A. Giannopoulos, P. Valettas and B.-H. Vritsiou, *Geometry of Isotropic Convex
  Bodies*, Mathematical Surveys and Monographs 196, American Mathematical Society, 2014,
  Chapter 3.
-/

public section

open MeasureTheory Module Set ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace ConvexBody

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (K : ConvexBody E) {θ : E}

/-- A convex body of positive volume with barycenter `0` contains `0` in its interior. -/
theorem zero_mem_interior_of_integral_eq_zero (h0 : volume (K : Set E) ≠ 0)
    (hbar : ∫ x in (K : Set E), x = 0) : (0 : E) ∈ interior (K : Set E) := by
  have h := K.convex.setAverage_mem_interior h0 K.isCompact.measure_ne_top
  rwa [setAverage_eq, hbar, smul_zero] at h

/-- For a convex body of positive volume with barycenter `0` and a unit vector `θ`, the
`(n - 1)`-dimensional volume of the section by `{x | ⟪x, θ⟫ = t}` is continuous at `t = 0`. -/
theorem continuousAt_zero_euclideanHausdorffMeasure_inter_setOf_inner_eq
    (h0 : volume (K : Set E) ≠ 0) (hbar : ∫ x in (K : Set E), x = 0) (hθ : ‖θ‖ = 1) :
    ContinuousAt (fun t : ℝ ↦ μHE[finrank ℝ E - 1] ((K : Set E) ∩ {x | ⟪x, θ⟫ = t})) 0 := by
  simpa using K.convex.continuousAt_euclideanHausdorffMeasure_inter_setOf_inner_eq hθ
    (K.zero_mem_interior_of_integral_eq_zero h0 hbar)

/-- **Central sections are marginal densities at `0`.** Let `K` be a convex body of volume `1` with
barycenter `0` in a space of dimension `n`, let `X` be uniformly distributed on `K` and let `θ` be a
unit vector. Then the `(n - 1)`-dimensional volume of `K ∩ θ^⊥` is the value at `0` of the density
of `⟪X, θ⟫`: of every density `g` which is continuous at `0`. One such density is
`t ↦ μHE[n - 1] (K ∩ {x | ⟪x, θ⟫ = t})`, by `MeasureTheory.pdf.IsUniform.hasLaw_inner` and
`ConvexBody.continuousAt_zero_euclideanHausdorffMeasure_inter_setOf_inner_eq`. -/
theorem euclideanHausdorffMeasure_inter_setOf_inner_eq_zero_of_hasLaw_inner
    (h1 : volume (K : Set E) = 1) (hbar : ∫ x in (K : Set E), x = 0) (hθ : ‖θ‖ = 1)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : Ω → E} (hX : pdf.IsUniform X K P)
    {g : ℝ → ℝ≥0∞} (hg : AEMeasurable g) (hgX : HasLaw (fun ω ↦ ⟪X ω, θ⟫) (volume.withDensity g) P)
    (hg0 : ContinuousAt g 0) :
    μHE[finrank ℝ E - 1] ((K : Set E) ∩ {x | ⟪x, θ⟫ = 0}) = g 0 := by
  simpa [h1] using (K.convex.eq_inv_mul_euclideanHausdorffMeasure_of_hasLaw_inner hθ hX hg hgX
    (K.zero_mem_interior_of_integral_eq_zero (by simp [h1]) hbar) (by simpa using hg0)).symm

end ConvexBody
