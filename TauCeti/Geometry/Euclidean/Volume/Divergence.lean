/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Trace
public import TauCeti.Geometry.Euclidean.Volume.Polar
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.MeasureTheory.Integral.DivergenceTheorem.Ball

/-!
# The divergence theorem on spherical shells

Let `E` be a finite-dimensional real inner product space of dimension `n`, and let `V : E → E` be
a vector field of class `C¹` near the closed shell `r₁ ≤ ‖x - c‖ ≤ r₂`, `0 ≤ r₁ ≤ r₂`. This file
proves the **divergence theorem** on the open shell `ball c r₂ \ closedBall c r₁`:

`∫_{r₁ < ‖x - c‖ < r₂} div V = ∫_{‖x - c‖ = r₂} ⟪V, ν⟫ dS - ∫_{‖x - c‖ = r₁} ⟪V, ν⟫ dS`,

where `div V x = tr (DV x)`, `ν x = (x - c) / ‖x - c‖` is the outward radial unit normal of the
spheres, and `dS` is the `(n - 1)`-dimensional Hausdorff measure `μHE[n - 1]`. Both boundary
spheres are oriented by the radial normal, so the inner sphere enters with a minus sign. The
spheres are boundaries of the shells exhausting an exterior region, which is how flux
integrals at infinity are compared: the difference of the fluxes of `V` through two large spheres
is the integral of `div V` over the shell between them. For `r₁ = 0` the shell is the ball minus
its centre, and the inner flux vanishes.

## The argument

This is the divergence theorem on a shell with Mathlib's polar-coordinate surface measure
(`TauCeti.setIntegral_ball_sdiff_closedBall_trace_fderiv`), whose flux through the sphere of
radius `s` is `s ^ (n - 1) ∫_{θ ∈ S} ⟪V (c + s θ), θ⟫ dvolume.toSphere`. On a sphere of positive
radius, Hausdorff measure is the transported surface measure
(`TauCeti.setIntegral_sphere_eq_smul_integral_toSphere`), and `⟪V x, ν x⟫` at `x = c + s θ` is
`⟪V (c + s θ), θ⟫`, so the two fluxes agree. On the sphere of radius zero both fluxes vanish: the
integrand `⟪V x, x - c⟫ / ‖x - c‖` is zero at `c`, and the surface measure has barycentre zero
(`MeasureTheory.Measure.integral_inner_coe_toSphere`).

## Main results

* `TauCeti.integral_divergence_ball_sdiff_closedBall`: **the divergence theorem on a spherical
  shell**.
* `TauCeti.integral_divergence_ball_sdiff_closedBall_of_add_dist_le`: **the divergence theorem on
  a non-concentric spherical shell** `ball c₂ r₂ \ closedBall c₁ r₁`.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., Appendix C.2 (the Gauss–Green theorem)
  and Appendix C.3 (polar coordinates).
-/

public section

open MeasureTheory Measure Metric Set Module
open scoped InnerProductSpace Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {c : E} {r₁ r₂ : ℝ}

/-- The flux of `V` through `sphere c s`, `s ≥ 0`, against Hausdorff measure is its flux in
Mathlib's polar-coordinate surface measure on the unit sphere. -/
private lemma setIntegral_sphere_inner_div_norm {V : E → E} {s : ℝ} (hs : 0 ≤ s) :
    ∫ x in sphere c s, ⟪V x, x - c⟫_ℝ / ‖x - c‖ ∂μHE[finrank ℝ E - 1] =
      s ^ (finrank ℝ E - 1) * ∫ θ : sphere (0 : E) 1, ⟪V (c + s • (θ : E)), θ⟫_ℝ
        ∂(volume : Measure E).toSphere := by
  rcases hs.eq_or_lt with rfl | hs
  · -- Both fluxes vanish: the integrand is zero at `c`, and the surface measure has barycentre
    -- zero.
    simp [Measure.integral_inner_coe_toSphere]
  rw [setIntegral_sphere_eq_smul_integral_toSphere c hs, smul_eq_mul]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
  simp only [add_sub_cancel_left, inner_smul_right, norm_smul, norm_eq_of_mem_sphere θ, mul_one,
    Real.norm_of_nonneg hs.le]
  field_simp

/-- **The divergence theorem on a spherical shell.** Let `V : E → E` be a vector field of class
`C¹` near the closed shell `r₁ ≤ ‖x - c‖ ≤ r₂`, where `0 ≤ r₁ ≤ r₂`. Then the integral of its
divergence `tr (DV)` over the open shell `ball c r₂ \ closedBall c r₁` is the flux of `V` through
the outer sphere minus its flux through the inner sphere, both for the radial unit normal
`(x - c) / ‖x - c‖` and `(n - 1)`-dimensional Hausdorff measure. For `r₁ = 0` the inner flux is
zero. -/
theorem integral_divergence_ball_sdiff_closedBall {V : E → E} (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂)
    (hV : ∀ x ∈ closedBall c r₂ \ ball c r₁, ContDiffAt ℝ 1 V x) :
    ∫ x in ball c r₂ \ closedBall c r₁, LinearMap.trace ℝ E (fderiv ℝ V x : E →ₗ[ℝ] E) =
      (∫ x in sphere c r₂, ⟪V x, x - c⟫_ℝ / ‖x - c‖ ∂μHE[finrank ℝ E - 1]) -
        ∫ x in sphere c r₁, ⟪V x, x - c⟫_ℝ / ‖x - c‖ ∂μHE[finrank ℝ E - 1] := by
  rw [setIntegral_ball_sdiff_closedBall_trace_fderiv c hr₁ hr hV,
    setIntegral_sphere_inner_div_norm (hr₁.trans hr), setIntegral_sphere_inner_div_norm hr₁]

/-- Non-concentric shell divergence theorem when the field is `C¹` on the outer closed ball. -/
private lemma integral_divergence_ball_sdiff_closedBall_of_contDiffAt_closedBall [Nontrivial E]
    {c₁ c₂ : E} {r₁ r₂ : ℝ} {W : E → E} (hr₁ : 0 ≤ r₁) (hsub : r₁ + dist c₁ c₂ ≤ r₂)
    (hW : ∀ x ∈ closedBall c₂ r₂, ContDiffAt ℝ 1 W x) :
    ∫ x in ball c₂ r₂ \ closedBall c₁ r₁, LinearMap.trace ℝ E (fderiv ℝ W x : E →ₗ[ℝ] E) =
      (∫ x in sphere c₂ r₂, ⟪W x, x - c₂⟫_ℝ / ‖x - c₂‖ ∂μHE[finrank ℝ E - 1]) -
        ∫ x in sphere c₁ r₁, ⟪W x, x - c₁⟫_ℝ / ‖x - c₁‖ ∂μHE[finrank ℝ E - 1] := by
  have hr₂ : 0 ≤ r₂ := by linarith [dist_nonneg (x := c₁) (y := c₂)]
  have hint₂ : IntegrableOn (fun x ↦ LinearMap.trace ℝ E (fderiv ℝ W x : E →ₗ[ℝ] E))
      (ball c₂ r₂) :=
    (ContinuousOn.integrableOn_compact (isCompact_closedBall c₂ r₂) fun x hx ↦
      (((LinearMap.trace ℝ E).comp (ContinuousLinearMap.coeLM ℝ)).continuous_of_finiteDimensional
        |>.continuousAt.comp ((hW x hx).fderiv_right (m := 0) (by norm_num)).continuousAt
        ).continuousWithinAt).mono_set ball_subset_closedBall
  have hae : (ball c₂ r₂ \ closedBall c₁ r₁ : Set E) =ᵐ[volume] ball c₂ r₂ \ ball c₁ r₁ :=
    ae_eq_set_sdiff .rfl <| by
      rw [← closedBall_sdiff_sphere]
      exact (sdiff_null_ae_eq_self (Measure.addHaar_sphere volume c₁ r₁)).symm
  rw [setIntegral_congr_set hae,
    setIntegral_sdiff measurableSet_ball hint₂ (ball_subset_ball' hsub),
    setIntegral_ball_trace_fderiv c₂ hr₂ hW,
    setIntegral_ball_trace_fderiv c₁ hr₁
      fun x hx ↦ hW x (closedBall_subset_closedBall' hsub hx),
    ← setIntegral_sphere_inner_div_norm hr₂, ← setIntegral_sphere_inner_div_norm hr₁]

/-- **The divergence theorem on a non-concentric spherical shell.** Let `c₁, c₂ : E` and
`0 ≤ r₁` satisfy `r₁ + dist c₁ c₂ ≤ r₂`, so that `closedBall c₁ r₁ ⊆ closedBall c₂ r₂`. For a
vector field `V` of class `C¹` near the closed shell `closedBall c₂ r₂ \ ball c₁ r₁`, the integral
of `tr (DV)` over `ball c₂ r₂ \ closedBall c₁ r₁` is the flux of `V` through `sphere c₂ r₂` minus
its flux through `sphere c₁ r₁`. -/
theorem integral_divergence_ball_sdiff_closedBall_of_add_dist_le {c₁ c₂ : E} {r₁ r₂ : ℝ} {V : E → E}
    (hr₁ : 0 ≤ r₁) (hsub : r₁ + dist c₁ c₂ ≤ r₂)
    (hV : ∀ x ∈ closedBall c₂ r₂ \ ball c₁ r₁, ContDiffAt ℝ 1 V x) :
    ∫ x in ball c₂ r₂ \ closedBall c₁ r₁, LinearMap.trace ℝ E (fderiv ℝ V x : E →ₗ[ℝ] E) =
      (∫ x in sphere c₂ r₂, ⟪V x, x - c₂⟫_ℝ / ‖x - c₂‖ ∂μHE[finrank ℝ E - 1]) -
        ∫ x in sphere c₁ r₁, ⟪V x, x - c₁⟫_ℝ / ‖x - c₁‖ ∂μHE[finrank ℝ E - 1] := by
  by_cases hE : Subsingleton E
  · have h1 : ball c₂ r₂ \ closedBall c₁ r₁ = ∅ := by
      ext x; simp [Subsingleton.elim x c₁, hr₁]
    have hs (c : E) (r : ℝ) :
        ∫ x in sphere c r, ⟪V x, x - c⟫_ℝ / ‖x - c‖ ∂μHE[finrank ℝ E - 1] = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun x _ ↦ by simp [Subsingleton.elim x c]
    rw [h1, setIntegral_empty, hs, hs, sub_zero]
  have : Nontrivial E := not_subsingleton_iff_nontrivial.1 hE
  obtain ⟨W, hW, hWV⟩ := exists_contDiffAt_closedBall_of_sdiff (k := 1) (by simp) hV
  have hVW : ∫ x in ball c₂ r₂ \ closedBall c₁ r₁,
        LinearMap.trace ℝ E (fderiv ℝ V x : E →ₗ[ℝ] E) =
      ∫ x in ball c₂ r₂ \ closedBall c₁ r₁,
        LinearMap.trace ℝ E (fderiv ℝ W x : E →ₗ[ℝ] E) :=
    setIntegral_congr_fun (measurableSet_ball.diff measurableSet_closedBall) fun x hx ↦ by
      have hdist : r₁ ≤ dist x c₁ := le_of_lt (by simpa [mem_closedBall] using hx.2)
      rw [(hWV x hdist).fderiv_eq]
  have hs₂ : ∫ x in sphere c₂ r₂, ⟪W x, x - c₂⟫_ℝ / ‖x - c₂‖ ∂μHE[finrank ℝ E - 1] =
      ∫ x in sphere c₂ r₂, ⟪V x, x - c₂⟫_ℝ / ‖x - c₂‖ ∂μHE[finrank ℝ E - 1] :=
    setIntegral_congr_fun isClosed_sphere.measurableSet fun x hx ↦ by
      rw [(hWV x (by linarith [dist_triangle x c₁ c₂, mem_sphere.1 hx])).eq_of_nhds]
  have hs₁ : ∫ x in sphere c₁ r₁, ⟪W x, x - c₁⟫_ℝ / ‖x - c₁‖ ∂μHE[finrank ℝ E - 1] =
      ∫ x in sphere c₁ r₁, ⟪V x, x - c₁⟫_ℝ / ‖x - c₁‖ ∂μHE[finrank ℝ E - 1] :=
    setIntegral_congr_fun isClosed_sphere.measurableSet fun x hx ↦ by
      rw [(hWV x (mem_sphere.1 hx).ge).eq_of_nhds]
  rw [hVW, integral_divergence_ball_sdiff_closedBall_of_contDiffAt_closedBall hr₁ hsub hW,
    hs₂, hs₁]

end TauCeti
