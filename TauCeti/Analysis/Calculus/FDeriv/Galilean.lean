/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import TauCeti.Analysis.Normed.Affine.Galilean
import TauCeti.Analysis.Calculus.FDeriv.Equiv

/-!
# Derivatives under Galilean transformations of spacetime

For a Galilean transformation `φ (t, x) = (t + a₀, R x + t w + a')` of `ℝ × E`
(`TauCeti.galileanEquiv`), this file shows that `φ` preserves sets of unique differentiability
and relates derivatives of functions transported by `φ` or `φ⁻¹` to derivatives of the original
function.

## Main results

* `TauCeti.uniqueDiffOn_galileanEquiv_image`: `φ` maps sets of unique differentiability to sets
  of unique differentiability.
* `TauCeti.fderivWithin_comp_galileanEquiv_symm`: the derivative of `f ∘ φ⁻¹` within `φ(D)` is
  the derivative of `f` within `D` composed with the inverse of the linear part of `φ`.
* `TauCeti.fderiv_comp_galileanEquiv`: the derivative of `f ∘ φ` at `q` is the derivative of `f`
  at `φ q` applied to the linear part of `φ`.
* `TauCeti.fderiv_comp_galileanEquiv_apply_one_zero`: in one spatial dimension, the time
  derivative of `f ∘ φ` is the material derivative `∂ₜf + w • ∂ₓf`.
-/

public section

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A Galilean transformation preserves sets of unique differentiability. -/
theorem uniqueDiffOn_galileanEquiv_image {R : E ≃ₗᵢ[ℝ] E} {w : E} {a : ℝ × E} {D : Set (ℝ × E)}
    (hD : UniqueDiffOn ℝ D) : UniqueDiffOn ℝ (galileanEquiv R w a '' D) :=
  coe_galileanEquiv R w a ▸ (galileanLinearEquiv R w).uniqueDiffOn_image_add a hD

/-- The derivative of `f ∘ φ⁻¹` within `φ(D)` at `φ q`, for a Galilean transformation `φ`, is the
derivative of `f` within `D` at `q` composed with the inverse of the linear part of `φ`. -/
theorem fderivWithin_comp_galileanEquiv_symm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (R : E ≃ₗᵢ[ℝ] E) (w : E) (a : ℝ × E) (f : ℝ × E → F) {D : Set (ℝ × E)} {q : ℝ × E}
    (hD : UniqueDiffWithinAt ℝ D q) (y : ℝ × E) :
    fderivWithin ℝ (fun r ↦ f ((galileanEquiv R w a).symm r)) (galileanEquiv R w a '' D)
        (galileanEquiv R w a q) y =
      fderivWithin ℝ f D q ((galileanLinearEquiv R w).symm y) := by
  simpa only [galileanEquiv_symm_apply, coe_galileanEquiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe] using
      congr($((galileanLinearEquiv R w).fderivWithin_comp_symm_sub a f hD) y)

/-- The derivative of `f ∘ φ` at `q`, for a Galilean transformation `φ`, is the derivative of
`f` at `φ q` applied to the linear part of `φ`. No differentiability hypothesis is needed. -/
theorem fderiv_comp_galileanEquiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (R : E ≃ₗᵢ[ℝ] E) (w : E) (a : ℝ × E) (f : ℝ × E → F) (q y : ℝ × E) :
    fderiv ℝ (f ∘ galileanEquiv R w a) q y =
      fderiv ℝ f (galileanEquiv R w a q) (galileanLinearEquiv R w y) := by
  have h : f ∘ galileanEquiv R w a = (fun r ↦ f (r + a)) ∘ galileanLinearEquiv R w := by
    funext r
    simp [coe_galileanEquiv]
  rw [h, (galileanLinearEquiv R w).comp_right_fderiv_apply, fderiv_comp_add_right,
    coe_galileanEquiv]

/-- Along a one-dimensional Galilean transformation `φ (t, x) = (t + a₀, R x + t * w + a')`, the
time derivative of `f ∘ φ` is the material derivative `∂ₜf + w • ∂ₓf`. No differentiability
hypothesis is needed. -/
theorem fderiv_comp_galileanEquiv_apply_one_zero {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (R : ℝ ≃ₗᵢ[ℝ] ℝ) (w : ℝ) (a : ℝ × ℝ) (f : ℝ × ℝ → F) (q : ℝ × ℝ) :
    fderiv ℝ (f ∘ galileanEquiv R w a) q (1, 0) =
      fderiv ℝ f (galileanEquiv R w a q) (1, 0) +
        w • fderiv ℝ f (galileanEquiv R w a q) (0, 1) := by
  rw [fderiv_comp_galileanEquiv, galileanLinearEquiv_apply]
  simp only [map_zero, zero_add, one_smul]
  rw [show ((1 : ℝ), w) = (1, 0) + w • (0, 1) by ext <;> simp, map_add, map_smul]

end TauCeti
