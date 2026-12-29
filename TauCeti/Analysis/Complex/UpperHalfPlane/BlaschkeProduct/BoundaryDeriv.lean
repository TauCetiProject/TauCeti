/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.BlaschkeProduct
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Complex.UpperHalfPlane.Topology

/-!
# The derivative on the real line of an exponential times a Blaschke product

Let `(aᵢ)` be a family of points of the upper half-plane `ℂ₊` with `∑ Im aᵢ / (1 + |aᵢ|²) < ∞`, and
`B` its Blaschke product. If `θ(z) = α e^{icz} B(z)` on `ℂ₊`, with `|α| = 1` and `c ≥ 0`, then
`|θ'(x)| = c + ∑ 2 Im aᵢ / |x - aᵢ|²` at every real `x` at which `θ` is differentiable and the `aᵢ`
do not accumulate
(`TauCeti.hasSum_norm_deriv_sub_of_eqOn_const_mul_cexp_mul_upperHalfPlaneBlaschkeProduct`).

## References

* A. Poltoratski, *Pointwise convergence of the non-linear Fourier transform*, Ann. of Math. (2)
  199 (2024), 741–793.
-/

public section

open Complex Filter Set Topology
open scoped ComplexConjugate
open UpperHalfPlane (upperHalfPlaneSet)

namespace TauCeti

variable {ι : Type*} {a : ι → ℂ} {θ : ℂ → ℂ}

/-- **The derivative of an exponential times a Blaschke product on the real line.** Let
`θ(z) = α e^{icz} B(z)` on the upper half-plane with `|α| = 1`, `c ≥ 0` and `B` the Blaschke product
of points `aᵢ` satisfying the Blaschke condition. If `θ` is differentiable at the real point `x` and
the `aᵢ` do not accumulate at `x`, then `|θ'(x)| = c + ∑ 2 Im aᵢ / |x - aᵢ|²`. -/
theorem hasSum_norm_deriv_sub_of_eqOn_const_mul_cexp_mul_upperHalfPlaneBlaschkeProduct
    (ha : ∀ i, 0 < (a i).im)
    (hs : Summable fun i ↦ (a i).im / (1 + ‖a i‖ ^ 2)) {α : ℂ} {c : ℝ} (hα : ‖α‖ = 1) (hc : 0 ≤ c)
    (hrep : EqOn θ (fun z ↦ α * cexp (I * c * z) * upperHalfPlaneBlaschkeProduct a z)
      upperHalfPlaneSet) {x : ℝ} (hx : (x : ℂ) ∉ closure (range fun i ↦ conj (a i)))
    (hθ : DifferentiableAt ℂ θ x) :
    HasSum (fun i ↦ 2 * (a i).im / ‖(x : ℂ) - a i‖ ^ 2) (‖deriv θ x‖ - c) := by
  set B := upperHalfPlaneBlaschkeProduct a
  set R : ℂ → ℂ := fun z ↦ α * cexp (I * c * z) * B z with hR
  have hB : DifferentiableAt ℂ B x := (differentiableOn_upperHalfPlaneBlaschkeProduct ha hs
    ).differentiableAt (isClosed_closure.isOpen_compl.mem_nhds hx)
  have hB0 : B x ≠ 0 := norm_ne_zero_iff.1 (by simp [B, ha])
  have hα0 : α ≠ 0 := norm_ne_zero_iff.1 (by simp [hα])
  have hRd : DifferentiableAt ℂ R x := by fun_prop
  -- `θ - R` is differentiable at `x`, and vanishes on the upper half-plane
  have hderiv : deriv θ x = deriv R x := by
    refine sub_eq_zero.1 ((deriv_sub hθ hRd).symm.trans
      (deriv_zero_of_frequently_const (c := 0) ?_))
    refine Frequently.filter_mono (f := 𝓝[upperHalfPlaneSet] (x : ℂ))
      (eventually_mem_nhdsWithin.mono fun z hz ↦ sub_eq_zero.2 (hrep hz)).frequently
      (nhdsWithin_mono _ fun z (hz : 0 < z.im) h ↦ hz.ne' ?_)
    rw [mem_singleton_iff.1 h, ofReal_im]
  have hsum := hasSum_im_logDeriv_upperHalfPlaneBlaschkeProduct_ofReal ha hs hx
  have hlog : logDeriv R x = ((c + (logDeriv B x).im : ℝ) : ℂ) * I := by
    have h1 : logDeriv (fun z : ℂ ↦ α * cexp (I * c * z)) x = I * c := by
      rw [logDeriv_const_mul _ _ hα0]
      have h2 : HasDerivAt (fun z : ℂ ↦ cexp (I * c * z)) (cexp (I * c * x) * (I * c)) x := by
        simpa using ((hasDerivAt_id (x : ℂ)).const_mul (I * c)).cexp
      rw [logDeriv_apply, h2.deriv, mul_div_cancel_left₀ _ (exp_ne_zero _)]
    have h3 : logDeriv B x = ((logDeriv B x).im : ℂ) * I := by
      rw [logDeriv_upperHalfPlaneBlaschkeProduct_ofReal ha hs hx]
      simp
    rw [hR, logDeriv_fun_mul (f := fun z ↦ α * cexp (I * c * z)) (x : ℂ)
      (mul_ne_zero hα0 (exp_ne_zero _)) hB0 (by fun_prop) hB, h1, h3]
    push_cast
    simp
    ring
  have hnorm : ‖R x‖ = 1 := by simp [R, B, hα, ha, norm_exp]
  have hnonneg : 0 ≤ c + (logDeriv B x).im :=
    add_nonneg hc (hsum.nonneg fun i ↦ div_nonneg (by linarith [ha i]) (by positivity))
  have h := congrArg norm hlog
  rw [logDeriv_apply, norm_div, hnorm, div_one, norm_mul, norm_I, mul_one, norm_real,
    Real.norm_of_nonneg hnonneg] at h
  rwa [hderiv, h, add_sub_cancel_left]

end TauCeti
