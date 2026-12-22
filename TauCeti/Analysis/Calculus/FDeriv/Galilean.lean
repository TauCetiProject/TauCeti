/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Topology.Algebra.ContinuousAffineEquiv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Equiv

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
* `TauCeti.fderivWithin_comp_galileanEquiv_symm`: the derivative of `f ∘ φ⁻¹` within `φ(D)` is
  the derivative of `f` within `D` composed with the inverse of the linear part of `φ`.
-/

public section

open Set
open scoped Pointwise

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
  rw [galileanEquiv, ContinuousAffineEquiv.trans_apply, ← ContinuousAffineEquiv.coe_coe,
    ContinuousAffineEquiv.constVAdd_coe, AffineEquiv.constVAdd_apply, vadd_eq_add, add_comm]
  ext <;> simp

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

/-- The inverse image of `D` under the inverse of the linear part of a Galilean transformation is
the image of `D` under the transformation, translated back. -/
private theorem neg_vadd_galileanEquiv_image (R : E ≃ₗᵢ[ℝ] E) (w : E) (a : ℝ × E)
    (D : Set (ℝ × E)) :
    -a +ᵥ (galileanEquiv R w a '' D) = (galileanLinearEquiv R w).symm ⁻¹' D := by
  have h : galileanEquiv R w a '' D = a +ᵥ galileanLinearEquiv R w '' D := by
    rw [← image_vadd, image_image]
    exact image_congr fun q _ ↦ Prod.ext (by simp [add_comm]) (by simp [add_comm])
  rw [h, neg_vadd_vadd, ContinuousLinearEquiv.image_eq_preimage_symm]

/-- A Galilean transformation preserves sets of unique differentiability. -/
theorem uniqueDiffOn_galileanEquiv_image {R : E ≃ₗᵢ[ℝ] E} {w : E} {a : ℝ × E} {D : Set (ℝ × E)}
    (hD : UniqueDiffOn ℝ D) : UniqueDiffOn ℝ (galileanEquiv R w a '' D) :=
  hD.image (f' := fun _ ↦ (galileanLinearEquiv R w : (ℝ × E) →L[ℝ] ℝ × E))
    (fun q _ ↦ (((galileanLinearEquiv R w).hasFDerivAt (x := q)).const_add a).hasFDerivWithinAt)
    fun _ _ ↦ (galileanLinearEquiv R w).surjective.denseRange

/-- The derivative of `f ∘ φ⁻¹` within `φ(D)` at `φ q`, for a Galilean transformation `φ`, is the
derivative of `f` within `D` at `q` composed with the inverse of the linear part of `φ`. -/
theorem fderivWithin_comp_galileanEquiv_symm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (R : E ≃ₗᵢ[ℝ] E) (w : E) (a : ℝ × E) (f : ℝ × E → F) {D : Set (ℝ × E)} {q : ℝ × E}
    (hD : UniqueDiffWithinAt ℝ D q) (y : ℝ × E) :
    fderivWithin ℝ (fun r ↦ f ((galileanEquiv R w a).symm r)) (galileanEquiv R w a '' D)
        (galileanEquiv R w a q) y =
      fderivWithin ℝ f D q ((galileanLinearEquiv R w).symm y) := by
  have hqa : (galileanLinearEquiv R w).symm (galileanEquiv R w a q - a) = q := by
    rw [← galileanEquiv_symm_apply, ContinuousAffineEquiv.symm_apply_apply]
  have hu : UniqueDiffWithinAt ℝ ((galileanLinearEquiv R w).symm ⁻¹' D)
      (galileanEquiv R w a q - a) := by
    rw [← ContinuousLinearEquiv.image_eq_preimage_symm,
      (galileanLinearEquiv R w).symm_apply_eq.1 hqa]
    exact (galileanLinearEquiv R w).hasFDerivWithinAt.uniqueDiffWithinAt_of_continuousLinearEquiv
      _ hD
  simp only [galileanEquiv_symm_apply]
  rw [fderivWithin_comp_sub (f := fun r ↦ f ((galileanLinearEquiv R w).symm r)),
    neg_vadd_galileanEquiv_image]
  have h := (galileanLinearEquiv R w).symm.comp_right_fderivWithin (f := f) hu
  rw [hqa] at h
  exact congr($h y)

end TauCeti
