/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Topology.Algebra.ContinuousAffineEquiv
import TauCeti.Analysis.Calculus.FDeriv.Equiv.Affine
import TauCeti.Topology.Algebra.ContinuousAffineEquiv

/-!
# Galilean transformations of spacetime

A Galilean transformation of the spacetime `ℝ × E` is an affine map
`φ (t, x) = (t + a₀, R x + t w + a')`, with `R` a linear isometry of space, `w` a boost velocity
and `(a₀, a')` a translation. This file defines these maps, computes their inverses, and relates
derivatives within `φ(D)` of a field transported by `φ` to derivatives within `D` of the original
field.

## Main declarations

* `TauCeti.galileanLinearEquiv`: the linear part `(t, x) ↦ (t, R x + t w)`, a shear of `ℝ × E`.
* `TauCeti.galileanEquiv`: the Galilean transformation `φ`.
* `TauCeti.galileanEquiv_symm`: its inverse is the Galilean transformation with rotation `R⁻¹`
  and boost velocity `-R⁻¹ w`.
* `TauCeti.galileanEquiv_refl_zero`: without rotation and boost it is the translation by `a`.
* `TauCeti.fderivWithin_comp_galileanEquiv_symm`: the derivative of `f ∘ φ⁻¹` within `φ(D)` is
  the derivative of `f` within `D` composed with the inverse of the linear part of `φ`.
-/

public section

open Set

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The linear part `(t, x) ↦ (t, R x + t w)` of a Galilean transformation, with `R` a linear
isometry of space and `w` the boost velocity. -/
def galileanLinearEquiv (R : E ≃ₗᵢ[ℝ] E) (w : E) : (ℝ × E) ≃L[ℝ] ℝ × E :=
  (ContinuousLinearEquiv.refl ℝ ℝ).skewProd R.toContinuousLinearEquiv
    ((ContinuousLinearMap.id ℝ ℝ).smulRight w)

/-- The linear part of a Galilean transformation maps `(t, x)` to `(t, R x + t w)`. -/
@[simp]
theorem galileanLinearEquiv_apply (R : E ≃ₗᵢ[ℝ] E) (w : E) (q : ℝ × E) :
    galileanLinearEquiv R w q = (q.1, R q.2 + q.1 • w) := by
  simp [galileanLinearEquiv]

/-- The inverse of the linear part of a Galilean transformation maps `(t, x)` to
`(t, R⁻¹ (x - t w))`. -/
@[simp]
theorem galileanLinearEquiv_symm_apply (R : E ≃ₗᵢ[ℝ] E) (w : E) (q : ℝ × E) :
    (galileanLinearEquiv R w).symm q = (q.1, R.symm (q.2 - q.1 • w)) := by
  simp [galileanLinearEquiv]

/-- The inverse of the linear part `(t, x) ↦ (t, R x + t w)` of a Galilean transformation is the
linear part with rotation `R⁻¹` and boost velocity `-R⁻¹ w`. -/
theorem galileanLinearEquiv_symm (R : E ≃ₗᵢ[ℝ] E) (w : E) :
    (galileanLinearEquiv R w).symm = galileanLinearEquiv R.symm (-R.symm w) := by
  ext q <;> simp [sub_eq_add_neg]

/-- The Galilean transformation `(t, x) ↦ (t + a₀, R x + t w + a')` of spacetime, with `R` a
linear isometry of space, `w` the boost velocity and `a = (a₀, a')` a spacetime translation. -/
def galileanEquiv (R : E ≃ₗᵢ[ℝ] E) (w : E) (a : ℝ × E) : (ℝ × E) ≃ᴬ[ℝ] ℝ × E :=
  (galileanLinearEquiv R w).toContinuousAffineEquiv.trans (.constVAdd ℝ (ℝ × E) a)

/-- A Galilean transformation maps `(t, x)` to `(t + a₀, R x + t w + a')`. -/
@[simp]
theorem galileanEquiv_apply (R : E ≃ₗᵢ[ℝ] E) (w : E) (a q : ℝ × E) :
    galileanEquiv R w a q = (q.1 + a.1, R q.2 + q.1 • w + a.2) := by
  ext <;> simp [galileanEquiv, add_comm]

/-- A Galilean transformation is its linear part followed by the translation by `a`. -/
theorem coe_galileanEquiv (R : E ≃ₗᵢ[ℝ] E) (w : E) (a : ℝ × E) :
    ⇑(galileanEquiv R w a) = fun q ↦ galileanLinearEquiv R w q + a := by
  ext q <;> simp

/-- The Galilean transformation without rotation and boost is the translation by `a`. -/
@[simp]
theorem galileanEquiv_refl_zero (a : ℝ × E) :
    galileanEquiv (.refl ℝ E) 0 a = .constVAdd ℝ (ℝ × E) a := by
  ext q <;> simp [add_comm]

/-- The inverse of a Galilean transformation subtracts the translation and applies the inverse of
the linear part. -/
@[simp]
theorem galileanEquiv_symm_apply (R : E ≃ₗᵢ[ℝ] E) (w : E) (a q : ℝ × E) :
    (galileanEquiv R w a).symm q = (galileanLinearEquiv R w).symm (q - a) := by
  rw [ContinuousAffineEquiv.symm_apply_eq]
  ext <;> simp

/-- **Inverses of Galilean transformations.** The inverse of `(t, x) ↦ (t + a₀, R x + t w + a')`
is the Galilean transformation with rotation `R⁻¹`, boost velocity `-R⁻¹ w` and translation
`(-a₀, a₀ R⁻¹ w - R⁻¹ a')`. -/
theorem galileanEquiv_symm (R : E ≃ₗᵢ[ℝ] E) (w : E) (a : ℝ × E) :
    (galileanEquiv R w a).symm =
      galileanEquiv R.symm (-R.symm w) (-a.1, a.1 • R.symm w - R.symm a.2) := by
  ext q
  · simp [sub_eq_add_neg]
  · simp only [galileanEquiv_symm_apply, galileanLinearEquiv_symm_apply, galileanEquiv_apply,
      Prod.snd_sub, map_sub, map_smul]
    module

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

end TauCeti
