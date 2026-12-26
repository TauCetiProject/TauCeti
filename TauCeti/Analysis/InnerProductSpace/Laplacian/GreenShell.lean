/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import TauCeti.Geometry.Euclidean.Volume.Divergence
import TauCeti.Analysis.Calculus.FDeriv.Smul
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace
import TauCeti.Geometry.Euclidean.Volume.Sphere

/-!
# Green's second identity on spherical shells

Let `E` be a finite-dimensional real inner product space of dimension `n`, and let `u`, `w` be
complex functions of class `C²` near the closed shell `r₁ ≤ ‖x - c‖ ≤ r₂`, `0 ≤ r₁ ≤ r₂`. This
file proves **Green's second identity** on the open shell `ball c r₂ \ closedBall c r₁`:

`∫_{r₁ < ‖x - c‖ < r₂} (u Δw - w Δu) = ∫_{‖x - c‖ = r₂} (u ∂_ν w - w ∂_ν u) dS
  - ∫_{‖x - c‖ = r₁} (u ∂_ν w - w ∂_ν u) dS`,

where `∂_ν` is the derivative along the radial unit vector `(x - c) / ‖x - c‖` and `dS` is the
`(n - 1)`-dimensional Hausdorff measure `μHE[n - 1]`. For `r₁ = 0` the inner sphere is the centre
and its term vanishes.

Shells exhaust both a punctured ball and an exterior region. The identity therefore compares a
solution of the Helmholtz equation `Δu + k²u = 0` with a test function or with a radial solution
across a point singularity, and it moves sphere integrals of solutions between two radii.

## The argument

Both sides are complex. The real part is the divergence theorem on the shell
(`TauCeti.integral_divergence_ball_sdiff_closedBall`) for the real vector field
`Re u ∇Re w - Im u ∇Im w - (Re w ∇Re u - Im w ∇Im u)`, whose inner product with `v` is
`Re (u ∂ᵥw - w ∂ᵥu)` and whose divergence is `Re (u Δw - w Δu)`: the terms `∇Re u · ∇Re w` and
`∇Im u · ∇Im w` cancel. The imaginary part is the real part of the identity for `u` and `-i w`.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., Appendix C.2 (Green's formulas).
-/

public section

open MeasureTheory Metric Module Set
open scoped Gradient Laplacian RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {c : E} {r₁ r₂ : ℝ} {u w : E → ℂ}

/-- The real vector field whose inner product with `v` is `Re (u ∂ᵥw)`. -/
private noncomputable def reField (u w : E → ℂ) (x : E) : E :=
  (Complex.reCLM ∘ u) x • ∇ (Complex.reCLM ∘ w) x -
    (Complex.imCLM ∘ u) x • ∇ (Complex.imCLM ∘ w) x

private theorem contDiffAt_reField {x : E} (hu : ContDiffAt ℝ 2 u x)
    (hw : ContDiffAt ℝ 2 w x) : ContDiffAt ℝ 1 (reField u w) x := by
  have hb := Complex.reCLM.contDiff.contDiffAt.comp x hw
  have hd := Complex.imCLM.contDiff.contDiffAt.comp x hw
  exact (((Complex.reCLM.contDiff.contDiffAt.comp x hu).of_le one_le_two).smul
    (hb.gradient_right (m := 1) le_rfl)).sub
    (((Complex.imCLM.contDiff.contDiffAt.comp x hu).of_le one_le_two).smul
      (hd.gradient_right (m := 1) le_rfl))

private theorem inner_reField {x : E} (hw : DifferentiableAt ℝ w x) (v : E) :
    ⟪reField u w x, v⟫ = (u x * fderiv ℝ w x v).re := by
  simp only [reField, inner_sub_left, real_inner_smul_left, inner_gradient_left,
    Complex.reCLM.fderiv_comp_left hw, Complex.imCLM.fderiv_comp_left hw,
    ContinuousLinearMap.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply,
    Function.comp_apply, Complex.mul_re]

/-- The divergence of `reField u w`: the gradient pairings
`⟪∇Re u, ∇Re w⟫ - ⟪∇Im u, ∇Im w⟫`, which cancel in Green's second identity, plus `Re (u Δw)`. -/
private theorem trace_fderiv_reField {x : E} (hu : ContDiffAt ℝ 2 u x)
    (hw : ContDiffAt ℝ 2 w x) :
    LinearMap.trace ℝ E (fderiv ℝ (reField u w) x : E →ₗ[ℝ] E) =
      ⟪∇ (Complex.reCLM ∘ u) x, ∇ (Complex.reCLM ∘ w) x⟫ -
        ⟪∇ (Complex.imCLM ∘ u) x, ∇ (Complex.imCLM ∘ w) x⟫ + (u x * Δ w x).re := by
  have ha := Complex.reCLM.contDiff.contDiffAt.comp x hu
  have hb := Complex.reCLM.contDiff.contDiffAt.comp x hw
  have hc := Complex.imCLM.contDiff.contDiffAt.comp x hu
  have hd := Complex.imCLM.contDiff.contDiffAt.comp x hw
  have da := ha.differentiableAt (by simp)
  have dc := hc.differentiableAt (by simp)
  have gb := (hb.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have gd := (hd.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero
  unfold reField
  rw [fderiv_fun_sub (da.fun_smul gb) (dc.fun_smul gd), ContinuousLinearMap.toLinearMap_sub,
    map_sub, trace_fderiv_smul da gb, trace_fderiv_smul dc gd]
  simp only [← laplacian_eq_trace_fderiv_gradient, ← inner_gradient_left,
    hw.laplacian_CLM_comp_left, Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply,
    Complex.mul_re]
  ring

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem sphere_subset_shell_left (hr : r₁ ≤ r₂) :
    sphere c r₁ ⊆ closedBall c r₂ \ ball c r₁ :=
  subset_sdiff.2 ⟨sphere_subset_closedBall.trans (closedBall_subset_closedBall hr),
    sphere_disjoint_ball⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem sphere_subset_shell_right (hr : r₁ ≤ r₂) :
    sphere c r₂ ⊆ closedBall c r₂ \ ball c r₁ :=
  subset_sdiff.2 ⟨sphere_subset_closedBall, sphere_disjoint_ball.mono_right (ball_subset_ball hr)⟩

/-- The real part of Green's second identity on a shell. -/
private theorem integral_re_mul_laplacian_sub_mul_laplacian [MeasurableSpace E] [BorelSpace E]
    (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂)
    (hu : ∀ x ∈ closedBall c r₂ \ ball c r₁, ContDiffAt ℝ 2 u x)
    (hw : ∀ x ∈ closedBall c r₂ \ ball c r₁, ContDiffAt ℝ 2 w x) :
    ∫ x in ball c r₂ \ closedBall c r₁, (u x * Δ w x - w x * Δ u x).re =
      (∫ x in sphere c r₂, (u x * fderiv ℝ w x (‖x - c‖⁻¹ • (x - c)) -
          w x * fderiv ℝ u x (‖x - c‖⁻¹ • (x - c))).re ∂μHE[finrank ℝ E - 1]) -
        ∫ x in sphere c r₁, (u x * fderiv ℝ w x (‖x - c‖⁻¹ • (x - c)) -
          w x * fderiv ℝ u x (‖x - c‖⁻¹ • (x - c))).re ∂μHE[finrank ℝ E - 1] := by
  have hshell : ball c r₂ \ closedBall c r₁ ⊆ closedBall c r₂ \ ball c r₁ :=
    sdiff_subset_sdiff ball_subset_closedBall ball_subset_closedBall
  have he := integral_divergence_ball_sdiff_closedBall (V := reField u w - reField w u) hr₁ hr
    fun x hx ↦ (contDiffAt_reField (hu x hx) (hw x hx)).sub
      (contDiffAt_reField (hw x hx) (hu x hx))
  have hflux (s : ℝ) (hs : sphere c s ⊆ closedBall c r₂ \ ball c r₁) :
      ∫ x in sphere c s, ⟪(reField u w - reField w u) x, x - c⟫ / ‖x - c‖
        ∂μHE[finrank ℝ E - 1] =
      ∫ x in sphere c s, (u x * fderiv ℝ w x (‖x - c‖⁻¹ • (x - c)) -
          w x * fderiv ℝ u x (‖x - c‖⁻¹ • (x - c))).re ∂μHE[finrank ℝ E - 1] := by
    refine setIntegral_congr_fun isClosed_sphere.measurableSet fun x hx ↦ ?_
    rw [div_eq_inv_mul, ← real_inner_smul_right, Pi.sub_apply, inner_sub_left,
      inner_reField ((hw x (hs hx)).differentiableAt (by simp)),
      inner_reField ((hu x (hs hx)).differentiableAt (by simp)), Complex.sub_re]
  rw [hflux r₂ (sphere_subset_shell_right hr), hflux r₁ (sphere_subset_shell_left hr)] at he
  rw [← he]
  refine setIntegral_congr_fun (measurableSet_ball.diff measurableSet_closedBall) fun x hx ↦ ?_
  rw [Pi.sub_def, fderiv_fun_sub ((contDiffAt_reField (hu x (hshell hx)) (hw x (hshell hx))
      ).differentiableAt one_ne_zero) ((contDiffAt_reField (hw x (hshell hx))
      (hu x (hshell hx))).differentiableAt one_ne_zero), ContinuousLinearMap.toLinearMap_sub,
    map_sub, trace_fderiv_reField (hu x (hshell hx)) (hw x (hshell hx)),
    trace_fderiv_reField (hw x (hshell hx)) (hu x (hshell hx)), real_inner_comm
      (∇ (Complex.reCLM ∘ w) x), real_inner_comm (∇ (Complex.imCLM ∘ w) x), Complex.sub_re]
  ring

/-- The imaginary part of Green's second identity on a shell: the real part for `u` and
`-i w`. -/
private theorem integral_im_mul_laplacian_sub_mul_laplacian [MeasurableSpace E] [BorelSpace E]
    (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂)
    (hu : ∀ x ∈ closedBall c r₂ \ ball c r₁, ContDiffAt ℝ 2 u x)
    (hw : ∀ x ∈ closedBall c r₂ \ ball c r₁, ContDiffAt ℝ 2 w x) :
    ∫ x in ball c r₂ \ closedBall c r₁, (u x * Δ w x - w x * Δ u x).im =
      (∫ x in sphere c r₂, (u x * fderiv ℝ w x (‖x - c‖⁻¹ • (x - c)) -
          w x * fderiv ℝ u x (‖x - c‖⁻¹ • (x - c))).im ∂μHE[finrank ℝ E - 1]) -
        ∫ x in sphere c r₁, (u x * fderiv ℝ w x (‖x - c‖⁻¹ • (x - c)) -
          w x * fderiv ℝ u x (‖x - c‖⁻¹ • (x - c))).im ∂μHE[finrank ℝ E - 1] := by
  have hw' : ∀ x ∈ closedBall c r₂ \ ball c r₁, ContDiffAt ℝ 2 (-Complex.I • w) x :=
    fun x hx ↦ (hw x hx).const_smul (-Complex.I)
  have h := integral_re_mul_laplacian_sub_mul_laplacian hr₁ hr hu hw'
  have hshell : ball c r₂ \ closedBall c r₁ ⊆ closedBall c r₂ \ ball c r₁ :=
    sdiff_subset_sdiff ball_subset_closedBall ball_subset_closedBall
  have hΔ : ∫ x in ball c r₂ \ closedBall c r₁,
      (u x * Δ (-Complex.I • w) x - (-Complex.I • w) x * Δ u x).re =
      ∫ x in ball c r₂ \ closedBall c r₁, (u x * Δ w x - w x * Δ u x).im := by
    refine setIntegral_congr_fun (measurableSet_ball.diff measurableSet_closedBall)
      fun x hx ↦ ?_
    rw [InnerProductSpace.laplacian_smul _ (hw x (hshell hx))]
    simp only [Pi.smul_apply, smul_eq_mul, Complex.sub_re, Complex.mul_re, Complex.neg_re,
      Complex.neg_im, Complex.I_re, Complex.I_im, Complex.sub_im, Complex.mul_im]
    ring
  have hd (s : ℝ) : ∫ x in sphere c s, (u x * fderiv ℝ (-Complex.I • w) x
        (‖x - c‖⁻¹ • (x - c)) - (-Complex.I • w) x * fderiv ℝ u x (‖x - c‖⁻¹ • (x - c))).re
        ∂μHE[finrank ℝ E - 1] =
      ∫ x in sphere c s, (u x * fderiv ℝ w x (‖x - c‖⁻¹ • (x - c)) -
          w x * fderiv ℝ u x (‖x - c‖⁻¹ • (x - c))).im ∂μHE[finrank ℝ E - 1] := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [fderiv_const_smul_field, Pi.smul_apply, smul_apply,
      smul_eq_mul, Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re,
      Complex.I_im, Complex.sub_im, Complex.mul_im]
    ring
  rwa [hΔ, hd, hd] at h

/-- The boundary integrand `u ∂_ν w - w ∂_ν u` is integrable on a sphere near which `u` and `w`
are `C¹`. -/
private theorem integrableOn_sphere_flux [MeasurableSpace E] [BorelSpace E] {s : ℝ} (hs : 0 ≤ s)
    (hu : ∀ x ∈ sphere c s, ContDiffAt ℝ 1 u x) (hw : ∀ x ∈ sphere c s, ContDiffAt ℝ 1 w x) :
    IntegrableOn (fun x ↦ u x * fderiv ℝ w x (‖x - c‖⁻¹ • (x - c)) -
      w x * fderiv ℝ u x (‖x - c‖⁻¹ • (x - c))) (sphere c s) μHE[finrank ℝ E - 1] := by
  refine ContinuousOn.integrableOn_sphere_euclideanHausdorffMeasure ?_
  rcases hs.eq_or_lt' with rfl | hs0
  · rw [sphere_zero]
    exact continuousOn_singleton _ _
  refine fun x hx ↦ ContinuousAt.continuousWithinAt ?_
  have hv : ContinuousAt (fun y ↦ ‖y - c‖⁻¹ • (y - c)) x :=
    ((continuous_norm.comp (continuous_sub_right c)).continuousAt.inv₀
      (norm_ne_zero_iff.2 (sub_ne_zero.2 (ne_of_mem_sphere hx hs0.ne')))).smul
      (continuous_sub_right c).continuousAt
  exact ((hu x hx).continuousAt.mul (((hw x hx).continuousAt_fderiv one_ne_zero).clm_apply hv)).sub
    ((hw x hx).continuousAt.mul (((hu x hx).continuousAt_fderiv one_ne_zero).clm_apply hv))

/-- **Green's second identity on a spherical shell.** Let `u`, `w` be complex functions of class
`C²` near the closed shell `r₁ ≤ ‖x - c‖ ≤ r₂`, where `0 ≤ r₁ ≤ r₂`. Then the integral of
`u Δw - w Δu` over the open shell `ball c r₂ \ closedBall c r₁` is the boundary integral of
`u ∂_ν w - w ∂_ν u` over the outer sphere minus that over the inner sphere. Here `∂_ν` is the
derivative along the radial unit vector `(x - c) / ‖x - c‖`, and the spheres carry
`(n - 1)`-dimensional Hausdorff measure. -/
theorem setIntegral_ball_sdiff_closedBall_mul_laplacian_sub_mul_laplacian [MeasurableSpace E]
    [BorelSpace E] (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂)
    (hu : ∀ x ∈ closedBall c r₂ \ ball c r₁, ContDiffAt ℝ 2 u x)
    (hw : ∀ x ∈ closedBall c r₂ \ ball c r₁, ContDiffAt ℝ 2 w x) :
    ∫ x in ball c r₂ \ closedBall c r₁, (u x * Δ w x - w x * Δ u x) =
      (∫ x in sphere c r₂, (u x * fderiv ℝ w x (‖x - c‖⁻¹ • (x - c)) -
          w x * fderiv ℝ u x (‖x - c‖⁻¹ • (x - c))) ∂μHE[finrank ℝ E - 1]) -
        ∫ x in sphere c r₁, (u x * fderiv ℝ w x (‖x - c‖⁻¹ • (x - c)) -
          w x * fderiv ℝ u x (‖x - c‖⁻¹ • (x - c))) ∂μHE[finrank ℝ E - 1] := by
  -- Every integrand is continuous on the closed shell or on its boundary spheres.
  have hint : IntegrableOn (fun x ↦ u x * Δ w x - w x * Δ u x) (ball c r₂ \ closedBall c r₁) :=
    (ContinuousOn.integrableOn_compact ((isCompact_closedBall c r₂).diff isOpen_ball)
      fun x hx ↦ (((hu x hx).continuousAt.mul (hw x hx).continuousAt_laplacian).sub
        ((hw x hx).continuousAt.mul (hu x hx).continuousAt_laplacian)).continuousWithinAt
      ).mono_set (sdiff_subset_sdiff ball_subset_closedBall ball_subset_closedBall)
  have hflux {s : ℝ} (hs : 0 ≤ s) (hsK : sphere c s ⊆ closedBall c r₂ \ ball c r₁) :=
    integrableOn_sphere_flux hs (fun x hx ↦ (hu x (hsK hx)).of_le one_le_two)
      fun x hx ↦ (hw x (hsK hx)).of_le one_le_two
  have h₂ := hflux (hr₁.trans hr) (sphere_subset_shell_right hr)
  have h₁ := hflux hr₁ (sphere_subset_shell_left hr)
  apply Complex.ext
  · rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint, Complex.sub_re,
      ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm h₂, ← Complex.reCLM_apply,
      ← Complex.reCLM.integral_comp_comm h₁]
    exact integral_re_mul_laplacian_sub_mul_laplacian hr₁ hr hu hw
  · rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint, Complex.sub_im,
      ← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm h₂, ← Complex.imCLM_apply,
      ← Complex.imCLM.integral_comp_comm h₁]
    exact integral_im_mul_laplacian_sub_mul_laplacian hr₁ hr hu hw

end TauCeti
