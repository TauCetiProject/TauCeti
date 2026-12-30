/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Geometry.Euclidean.Circle
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Integral.Circle.LIntegral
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
* `Measurable.lintegral_mul_edist_eq_setLIntegral_ray`: the potential of a density for the kernel
  `|x - y|⁻¹` is the integral over the directions of its integrals over the rays from `x`.
* `TauCeti.setLIntegral_Ioi_add_smul_add_setLIntegral_Ioi_add_smul_neg`: the integrals over two
  opposite rays add up to the integral over the line.
-/

public section

open MeasureTheory Set
open scoped ENNReal Real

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

/-- **Polar coordinates about `x`** for the kernel `|x - y|⁻¹`, which cancels the Jacobian: the
potential at `x` of a density `f` on the plane is the integral over the directions of the integrals
of `f` over the rays from `x`. -/
theorem Measurable.lintegral_mul_edist_eq_setLIntegral_ray {f : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞}
    (hf : Measurable f) (x : EuclideanSpace ℝ (Fin 2)) :
    ∫⁻ y, f y * EDist.edist x y ^ (-1 : ℝ) = ∫⁻ θ in Ioc 0 (2 * π), ∫⁻ r in Ioi (0 : ℝ),
      f (x + r • (TauCeti.circleSphereHomeomorph θ : EuclideanSpace ℝ (Fin 2))) := by
  let e := Complex.orthonormalBasisOneI.repr
  have he : MeasurePreserving e := e.measurePreserving
  have hcircle (r θ : ℝ) : e (circleMap 0 r θ) =
      r • (TauCeti.circleSphereHomeomorph θ : EuclideanSpace ℝ (Fin 2)) := by
    rw [← TauCeti.add_polarCoord_symm_eq_circleMap 0 (r, θ), zero_add,
      TauCeti.orthonormalBasisOneI_repr_polarCoord_symm]
  have hm : Measurable fun y => f (x + y) * EDist.edist x (x + y) ^ (-1 : ℝ) :=
    (hf.comp (by fun_prop)).mul (by fun_prop)
  rw [← lintegral_add_left_eq_self _ x, ← he.lintegral_comp hm,
    ← TauCeti.lintegral_Ioc_lintegral_Ioi_circleMap_eq_lintegral
      (g := fun z => f (x + e z) * EDist.edist x (x + e z) ^ (-1 : ℝ)) (hm.comp he.measurable) 0 0,
    zero_add]
  refine lintegral_congr fun θ => setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr0 : ENNReal.ofReal r ≠ 0 := by simpa using hr
  have hd : EDist.edist x (x + r • (TauCeti.circleSphereHomeomorph θ : EuclideanSpace ℝ (Fin 2))) =
      ENNReal.ofReal r := by
    rw [edist_dist, dist_self_add_right, norm_smul, norm_eq_of_mem_sphere, mul_one,
      Real.norm_of_nonneg hr.le]
  simp only [hcircle, hd]
  rw [ENNReal.rpow_neg_one, mul_left_comm, ENNReal.mul_inv_cancel hr0 ENNReal.ofReal_ne_top,
    mul_one]

/-- The integrals of a function over the two opposite rays from `x` in the directions `v` and `-v`
add up to its integral over the line. -/
theorem TauCeti.setLIntegral_Ioi_add_smul_add_setLIntegral_Ioi_add_smul_neg {E : Type*}
    [AddCommGroup E] [Module ℝ E] (f : E → ℝ≥0∞) (x v : E) :
    (∫⁻ r in Ioi (0 : ℝ), f (x + r • v)) + ∫⁻ r in Ioi (0 : ℝ), f (x + r • -v) =
      ∫⁻ r : ℝ, f (x + r • v) := by
  have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
    measurableEmbedding_neg (fun r : ℝ => f (x + r • v)) (Iio 0)
  simp only [neg_preimage, neg_Iio, neg_zero] at h
  simp only [smul_neg, ← neg_smul, h]
  rw [add_comm, setLIntegral_congr Ioi_ae_eq_Ici, ← compl_Iio,
    lintegral_add_compl _ measurableSet_Iio]
