/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import TauCeti.Analysis.MvPolynomial.Sphere
public import TauCeti.RingTheory.MvPolynomial.PolynomialVectorFields
import TauCeti.Analysis.MvPolynomial.Divergence
import TauCeti.MeasureTheory.Integral.DivergenceTheorem.Ball

/-!
# The divergence theorem for polynomial fields on the unit ball

Let `v : σ → MvPolynomial σ ℝ` be a real polynomial vector field on `EuclideanSpace ℝ σ`. On the
unit sphere its normal component is the restriction of the polynomial `∑ᵢ Xᵢ vᵢ`, so the divergence
theorem on the unit ball reads

`∫_B ∑ᵢ ∂ᵢvᵢ = ∫_S ∑ᵢ Xᵢ vᵢ`.

The left side is the integral of the formal divergence `TauCeti.polyDivergence v`, the right side
the integral of `MvPolynomial.sphereEval (∑ᵢ Xᵢ vᵢ)` for the surface measure `μ.toSphere`.

## Main results

* `MvPolynomial.setIntegral_ball_polyDivergence`: the divergence theorem for polynomial fields.
* `MvPolynomial.setIntegral_ball_laplacian`: the integral of `Δu` over the ball is the integral of
  the normal derivative of `u` over the sphere.

## References

* L. C. Evans, *Partial Differential Equations*, Appendix C.2 (the Gauss–Green theorem).
-/

public section

open MeasureTheory Metric TauCeti

namespace MvPolynomial

variable {σ : Type*} [Fintype σ]

/-- **The divergence theorem for a polynomial field on the unit ball**: the integral of the
divergence over the ball is the integral of the normal component `∑ᵢ Xᵢ vᵢ` over the sphere. -/
theorem setIntegral_ball_polyDivergence (μ : Measure (EuclideanSpace ℝ σ)) [μ.IsAddHaarMeasure]
    (v : σ → MvPolynomial σ ℝ) :
    ∫ x in ball (0 : EuclideanSpace ℝ σ) 1, polynomialEvalₗ σ (polyDivergence v) x ∂μ =
      ∫ θ, sphereEval (∑ i, X i * v i) θ ∂μ.toSphere := by
  have h := setIntegral_ball_trace_fderiv (μ := μ) (0 : EuclideanSpace ℝ σ) zero_le_one
    (V := fun y ↦ WithLp.toLp 2 fun l ↦ polynomialEvalₗ σ (v l) y)
    fun x _ ↦ (contDiff_toLp_polynomialEvalₗ v).contDiffAt
  simp only [trace_fderiv_toLp_polynomialEvalₗ, one_pow, one_mul, one_smul, zero_add] at h
  rw [h]
  refine integral_congr_ae (.of_forall fun θ ↦ ?_)
  simp [PiLp.inner_apply]

/-- Green's formula for a polynomial `u`, tested with `1`: the integral of `Δu` over the unit ball
is the integral of the normal derivative `∑ᵢ Xᵢ ∂ᵢu` over the unit sphere. -/
theorem setIntegral_ball_laplacian (μ : Measure (EuclideanSpace ℝ σ)) [μ.IsAddHaarMeasure]
    (u : MvPolynomial σ ℝ) :
    ∫ x in ball (0 : EuclideanSpace ℝ σ) 1, polynomialEvalₗ σ (laplacian u) x ∂μ =
      ∫ θ, sphereEval (∑ i, X i * pderiv i u) θ ∂μ.toSphere := by
  simpa only [polyDivergence_apply, ← laplacian_apply] using
    setIntegral_ball_polyDivergence μ fun i ↦ pderiv i u

end MvPolynomial
