/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Topology.Algebra.ContinuousAffineEquiv
import TauCeti.Topology.Algebra.ContinuousAffineEquiv

/-!
# Galilean transformations of spacetime

A Galilean transformation of the spacetime `ℝ × E` is an affine map
`φ (t, x) = (t + a₀, R x + t w + a')`, with `R` a linear isometry of space, `w` a boost velocity
and `(a₀, a')` a translation. This file defines these maps, computes their inverses and defines
their action on curves in space.

## Main declarations

* `TauCeti.galileanLinearEquiv`: the linear part `(t, x) ↦ (t, R x + t w)`, a shear of `ℝ × E`.
* `TauCeti.galileanEquiv`: the Galilean transformation `φ`.
* `TauCeti.galileanEquiv_symm`: its inverse is the Galilean transformation with rotation `R⁻¹`
  and boost velocity `-R⁻¹ w`.
* `TauCeti.galileanEquiv_refl_zero`: without rotation and boost it is the translation by `a`.
* `TauCeti.galileanCurve`: the space component of the image under `φ` of the graph of a curve
  `ℝ → E`.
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

/-! ### Transforms of curves -/

/-- The Galilean transform of a curve `x`: the image of the graph of `x` under
`(t, x) ↦ (t + a₀, R x + t w + a')` is the graph of this curve. -/
def galileanCurve (R : E ≃ₗᵢ[ℝ] E) (w : E) (a : ℝ × E) (x : ℝ → E) : ℝ → E :=
  fun s ↦ R (x (s - a.1)) + (s - a.1) • w + a.2

/-- The value of the Galilean transform of a curve. -/
theorem galileanCurve_apply (R : E ≃ₗᵢ[ℝ] E) (w : E) (a : ℝ × E) (x : ℝ → E) (s : ℝ) :
    galileanCurve R w a x s = R (x (s - a.1)) + (s - a.1) • w + a.2 := (rfl)

/-- The value of the Galilean transform of a curve at a transformed time. -/
@[simp]
theorem galileanCurve_add (R : E ≃ₗᵢ[ℝ] E) (w : E) (a : ℝ × E) (x : ℝ → E) (t : ℝ) :
    galileanCurve R w a x (t + a.1) = R (x t) + t • w + a.2 := by
  simp [galileanCurve_apply]

/-- The points of the transformed curve are the images of the points of the curve. -/
theorem galileanEquiv_mk_apply (R : E ≃ₗᵢ[ℝ] E) (w : E) (a : ℝ × E) (x : ℝ → E) (s : ℝ) :
    galileanEquiv R w a (s - a.1, x (s - a.1)) = (s, galileanCurve R w a x s) := by
  simp [galileanCurve_apply]

/-- The transform by the inverse Galilean transformation is inverse to the transform. -/
@[simp]
theorem galileanCurve_symm_galileanCurve (R : E ≃ₗᵢ[ℝ] E) (w : E) (a : ℝ × E) (x : ℝ → E) :
    galileanCurve R.symm (-R.symm w) (-a.1, a.1 • R.symm w - R.symm a.2)
      (galileanCurve R w a x) = x := by
  ext t
  simp only [galileanCurve_apply, sub_neg_eq_add, add_sub_cancel_right, map_add, map_smul,
    LinearIsometryEquiv.symm_apply_apply]
  module

/-- The Galilean transform is injective on curves, over corresponding sets of times. -/
@[simp]
theorem eqOn_galileanCurve_iff (R : E ≃ₗᵢ[ℝ] E) (w : E) (a : ℝ × E) {J : Set ℝ}
    {x y : ℝ → E} :
    EqOn (galileanCurve R w a x) (galileanCurve R w a y) ((· - a.1) ⁻¹' J) ↔ EqOn x y J := by
  refine ⟨fun h t ht ↦ ?_, fun h s hs ↦ by simp only [galileanCurve_apply, h hs]⟩
  simpa using h (show t + a.1 ∈ (· - a.1) ⁻¹' J by simpa using ht)

/-- Every curve is the Galilean transform of a curve. -/
theorem galileanCurve_surjective (R : E ≃ₗᵢ[ℝ] E) (w : E) (a : ℝ × E) :
    Function.Surjective (galileanCurve R w a) := fun y ↦
  ⟨fun t ↦ R.symm (y (t + a.1) - t • w - a.2), funext fun s ↦ by
    simp only [galileanCurve_apply, sub_add_cancel, LinearIsometryEquiv.apply_symm_apply]
    abel⟩

end TauCeti
