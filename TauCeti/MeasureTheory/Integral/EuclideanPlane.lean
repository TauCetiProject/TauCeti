/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Geometry.Euclidean.Circle
import TauCeti.MeasureTheory.Integral.PolarCoord

/-!
# Polar integration on the Euclidean plane

Polar coordinates on `EuclideanSpace ℝ (Fin 2)`, with the unit vector at the angle `θ` given by
`TauCeti.circleSphereHomeomorph θ = (cos θ, sin θ)`. These are the polar formulas on `ℂ` of
`TauCeti.MeasureTheory.Integral.PolarCoord`, read in real orthonormal coordinates.

## Main statements

* `TauCeti.integrableOn_smul_comp_smul_circleSphereHomeomorph_iff`: a function on the plane is
  integrable exactly when its polar pullback, weighted by the radius, is integrable on
  `(0, ∞) × (-π, π)`.
* `MeasureTheory.Integrable.integral_eq_integral_circleSphereHomeomorph`: the integral of an
  integrable function is the iterated integral over the radius and the angle.
-/

public section

open MeasureTheory Set
open scoped Real

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : EuclideanSpace ℝ (Fin 2) → W}

/-- The polar pullback of a function on the Euclidean plane, weighted by the radius, is integrable
on `(0, ∞) × (-π, π)` exactly when the function is integrable. -/
theorem TauCeti.integrableOn_smul_comp_smul_circleSphereHomeomorph_iff :
    IntegrableOn (fun p : ℝ × ℝ ↦
        p.1 • f (p.1 • (circleSphereHomeomorph p.2 : EuclideanSpace ℝ (Fin 2))))
      (Ioi 0 ×ˢ Ioo (-π) π) ↔ Integrable f := by
  have e := Complex.orthonormalBasisOneI.repr.measurePreserving.integrable_comp_emb
    Complex.orthonormalBasisOneI.repr.toHomeomorph.measurableEmbedding (g := f)
  rw [← e, ← integrableOn_comp_complexPolarCoord_symm_iff, polarCoord_target]
  simp only [Function.comp_apply, orthonormalBasisOneI_repr_polarCoord_symm]

/-- **Polar integration on the Euclidean plane.** The integral of an integrable function is
`∫₀^∞ r ∫_{-π}^{π} f(r e(θ)) dθ dr`, with `e(θ) = (cos θ, sin θ)`. -/
theorem MeasureTheory.Integrable.integral_eq_integral_circleSphereHomeomorph
    (hf : Integrable f) :
    ∫ x, f x = ∫ r in Ioi (0 : ℝ), r • ∫ θ in -π..π,
      f (r • (TauCeti.circleSphereHomeomorph θ : EuclideanSpace ℝ (Fin 2))) := by
  let e := Complex.orthonormalBasisOneI.repr
  have he := e.toHomeomorph.measurableEmbedding
  have hcircle (r θ : ℝ) : e (circleMap 0 r θ) =
      r • (TauCeti.circleSphereHomeomorph θ : EuclideanSpace ℝ (Fin 2)) := by
    rw [← TauCeti.add_polarCoord_symm_eq_circleMap 0 (r, θ), zero_add,
      TauCeti.orthonormalBasisOneI_repr_polarCoord_symm]
  have hfe : Integrable (fun z ↦ f (e z)) := (e.measurePreserving.integrable_comp_emb he).2 hf
  rw [← e.measurePreserving.integral_comp he, hfe.integral_eq_integral_circleMap 0]
  simp only [hcircle]
