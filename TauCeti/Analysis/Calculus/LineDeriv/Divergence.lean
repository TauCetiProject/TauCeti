/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Analysis.InnerProductSpace.Basic
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.FDeriv.Smul
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Topology.Algebra.Module.Trace

/-!
# Integration by parts against a vector field

For a compactly supported `C¹` function `w` on a finite-dimensional real space and a vector field
`F` that is `C¹` near the support of `w`, the derivative of `w` along `F` integrates to minus
`w` times the divergence `div F = trace (DF)`:

`∫ Dw(x) (F x) = -∫ (div F)(x) w(x)`

against every additive Haar measure (`TauCeti.integral_fderiv_apply_eq_neg_integral_trace_mul`).
It is the vanishing of the integral of the divergence of the compactly supported field `w F`.

For the radial field `‖x‖ ^ s x` on an inner product space of dimension `n`, whose divergence is
`(n + s) ‖x‖ ^ s` away from the origin, this gives, for `w` vanishing near the origin,

`∫ ‖x‖ ^ s Dw(x) x = -(n + s) ∫ ‖x‖ ^ s w(x)`

(`TauCeti.integral_norm_rpow_mul_fderiv_apply_self`), the identity behind the ground state
representation of Hardy's inequality. More generally, for a scalar weight `φ` that is `C¹` near
the support of `w`, the field `φ(x) ‖x‖ ^ s x` has divergence `‖x‖ ^ s ((n + s) φ + Dφ(x) x)`
(`TauCeti.integral_norm_rpow_mul_mul_fderiv_apply_self`).

## Main results

* `TauCeti.integral_fderiv_apply_eq_neg_integral_trace_mul`: integration by parts against a
  vector field.
* `TauCeti.integral_norm_rpow_mul_mul_fderiv_apply_self`: its form for the weighted radial
  fields `φ(x) ‖x‖ ^ s x`.
* `TauCeti.integral_norm_rpow_mul_fderiv_apply_self`: its form for the radial fields
  `‖x‖ ^ s x`.
-/

public section

namespace TauCeti

open MeasureTheory Filter Module
open scoped Topology

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **Integration by parts against a vector field.** For a compactly supported `C¹` function
`w` and a vector field `F` that is `C¹` at every point of the support of `w`,
`∫ Dw(x) (F x) = -∫ (div F)(x) w(x)`, where `div F = trace (DF)`. Nothing is assumed about `F`
away from the support of `w`. -/
theorem integral_fderiv_apply_eq_neg_integral_trace_mul {w : E → ℝ} {F : E → E}
    (hw : ContDiff ℝ 1 w) (hc : HasCompactSupport w)
    (hF : ∀ x ∈ tsupport w, ContDiffAt ℝ 1 F x) :
    ∫ x, fderiv ℝ w x (F x) ∂μ =
      -∫ x, LinearMap.trace ℝ E (fderiv ℝ F x : E →ₗ[ℝ] E) * w x ∂μ := by
  -- a globally `C¹` field `G` agreeing with `F` near the support of `w`
  obtain ⟨G, hG, -, hGF⟩ := hc.isCompact.exists_contDiff_eventuallyEq 1 hF
  have h₁ (x : E) : fderiv ℝ w x (F x) = fderiv ℝ w x (G x) := by
    by_cases hx : x ∈ tsupport w
    · rw [(hGF x hx).eq_of_nhds]
    · simp [fderiv_of_notMem_tsupport ℝ hx]
  have h₂ (x : E) : LinearMap.trace ℝ E (fderiv ℝ F x : E →ₗ[ℝ] E) * w x =
      LinearMap.trace ℝ E (fderiv ℝ G x : E →ₗ[ℝ] E) * w x := by
    by_cases hx : x ∈ tsupport w
    · rw [(hGF x hx).fderiv_eq]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  simp only [h₁, h₂]
  have hdw : Continuous fun x ↦ fderiv ℝ w x := hw.continuous_fderiv one_ne_zero
  have hdG : Continuous fun x ↦ fderiv ℝ G x := hG.continuous_fderiv one_ne_zero
  -- the divergence of `w G` is `Dw(G) + w div G`, and it integrates to zero
  have htr (x : E) : LinearMap.trace ℝ E (fderiv ℝ (fun y ↦ w y • G y) x : E →ₗ[ℝ] E) =
      fderiv ℝ w x (G x) + LinearMap.trace ℝ E (fderiv ℝ G x : E →ₗ[ℝ] E) * w x := by
    rw [trace_fderiv_smul (hw.differentiable one_ne_zero x) (hG.differentiable one_ne_zero x)]
    ring
  have hzero : ∫ x, LinearMap.trace ℝ E (fderiv ℝ (fun y ↦ w y • G y) x : E →ₗ[ℝ] E) ∂μ = 0 := by
    have hW : ContDiff ℝ 1 fun y ↦ w y • G y := hw.smul hG
    have hWc : HasCompactSupport fun y ↦ w y • G y := hc.smul_right
    simp_rw [← traceCLM_apply]
    rw [(traceCLM ℝ E).integral_comp_comm ((hW.continuous_fderiv one_ne_zero)
      |>.integrable_of_hasCompactSupport (hWc.fderiv (𝕜 := ℝ))),
      integral_fderiv_eq_zero_of_hasCompactSupport hW hWc, map_zero]
  have hi₁ : Integrable (fun x ↦ fderiv ℝ w x (G x)) μ :=
    (hdw.clm_apply hG.continuous).integrable_of_hasCompactSupport
      ((hc.fderiv (𝕜 := ℝ)).mono' fun x hx ↦ subset_tsupport _ <|
        Function.mem_support.2 fun h ↦ Function.mem_support.1 hx (by simp [h]))
  have hi₂ : Integrable (fun x ↦ LinearMap.trace ℝ E (fderiv ℝ G x : E →ₗ[ℝ] E) * w x) μ :=
    ((continuous_trace.comp hdG).mul hw.continuous).integrable_of_hasCompactSupport
      hc.mul_left
  simp_rw [htr] at hzero
  rw [integral_add hi₁ hi₂] at hzero
  linarith

end NormedSpace

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **Integration by parts against a weighted radial field.** For a compactly supported `C¹`
function `w` vanishing near the origin, a real `s` and a scalar weight `φ` that is `C¹` at every
point of the support of `w`,
`∫ ‖x‖ ^ s φ(x) Dw(x) x = -∫ ‖x‖ ^ s ((n + s) φ(x) + Dφ(x) x) w(x)` with `n = dim E`: the
divergence of the field `φ(x) ‖x‖ ^ s x` is `‖x‖ ^ s ((n + s) φ(x) + Dφ(x) x)` away from the
origin. Nothing is assumed about `φ` away from the support of `w`. -/
theorem integral_norm_rpow_mul_mul_fderiv_apply_self (s : ℝ) {w φ : E → ℝ}
    (hw : ContDiff ℝ 1 w) (hc : HasCompactSupport w) (h0 : (0 : E) ∉ tsupport w)
    (hφ : ∀ x ∈ tsupport w, ContDiffAt ℝ 1 φ x) :
    ∫ x, ‖x‖ ^ s * φ x * fderiv ℝ w x x ∂μ =
      -∫ x, ‖x‖ ^ s * ((finrank ℝ E + s) * φ x + fderiv ℝ φ x x) * w x ∂μ := by
  have hne {x : E} (hx : x ∈ tsupport w) : x ≠ 0 := fun h ↦ h0 (h ▸ hx)
  have hrad {x : E} (hx : x ∈ tsupport w) : ContDiffAt ℝ 1 (fun y : E ↦ ‖y‖ ^ s • y) x :=
    (contDiffAt_norm_rpow_of_ne s (hne hx)).smul contDiffAt_id
  have h := integral_fderiv_apply_eq_neg_integral_trace_mul (μ := μ) hw hc
    (F := fun y : E ↦ φ y • ‖y‖ ^ s • y) fun x hx ↦ (hφ x hx).smul (hrad hx)
  calc ∫ x, ‖x‖ ^ s * φ x * fderiv ℝ w x x ∂μ
      = ∫ x, fderiv ℝ w x (φ x • ‖x‖ ^ s • x) ∂μ :=
        integral_congr_ae (.of_forall fun x ↦ by simp only [map_smul, smul_eq_mul]; ring)
    _ = _ := by
      rw [h]
      congr 1
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ tsupport w
      · simp only [trace_fderiv_smul ((hφ x hx).differentiableAt one_ne_zero)
          ((hrad hx).differentiableAt one_ne_zero), fderiv_norm_rpow_smul_self_of_ne s (hne hx),
          trace_rpow_smul_id_add_smulRight, map_smul, smul_eq_mul]
        ring
      · simp [image_eq_zero_of_notMem_tsupport hx]

/-- **Integration by parts against a radial field.** For a compactly supported `C¹` function `w`
vanishing near the origin and every real `s`,
`∫ ‖x‖ ^ s Dw(x) x = -(n + s) ∫ ‖x‖ ^ s w(x)` with `n = dim E`: the divergence of the field
`‖x‖ ^ s x` is `(n + s) ‖x‖ ^ s` away from the origin. -/
theorem integral_norm_rpow_mul_fderiv_apply_self (s : ℝ) {w : E → ℝ} (hw : ContDiff ℝ 1 w)
    (hc : HasCompactSupport w) (h0 : (0 : E) ∉ tsupport w) :
    ∫ x, ‖x‖ ^ s * fderiv ℝ w x x ∂μ = -((finrank ℝ E + s) * ∫ x, ‖x‖ ^ s * w x ∂μ) := by
  have h := integral_norm_rpow_mul_mul_fderiv_apply_self (μ := μ) s hw hc h0
    (φ := fun _ ↦ 1) fun _ _ ↦ contDiffAt_const
  simp only [mul_one, fderiv_const_apply, zero_apply,
    add_zero] at h
  rw [h, ← integral_const_mul]
  congr 1
  exact integral_congr_ae (.of_forall fun x ↦ by ring)

end InnerProductSpace

end TauCeti
