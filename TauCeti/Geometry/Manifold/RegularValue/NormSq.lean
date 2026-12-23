/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import TauCeti.Geometry.Manifold.RegularValue
import TauCeti.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.Geometry.Manifold.Morse.CriticalPoints

/-!
# Regular values of the squared norm and of linear functionals

On a real inner product space every nonzero value of `x ↦ ‖x‖²` is regular
(`TauCeti.isRegularValue_norm_sq`): the derivative at `x` is `v ↦ 2 ⟪x, v⟫`, which is onto as soon
as `x ≠ 0`. The same holds for every nonzero value of `x ↦ -‖x‖²`
(`TauCeti.isRegularValue_neg_norm_sq`), whose derivative is the negated one, and for every nonzero
value of the squared distance `x ↦ ‖x - c‖²` to a point `c` (`TauCeti.isRegularValue_norm_sub_sq`),
which is the squared norm composed with a translation. More generally, for any continuous linear
`A`, every nonzero value of the quadratic form `x ↦ ⟪A x, x⟫` is regular
(`ContinuousLinearMap.isRegularValue_inner_apply_self`): on the level `⟪A x, x⟫ = c ≠ 0`, the
derivative `v ↦ ⟪A v, x⟫ + ⟪A x, v⟫` takes the value `2 c` at `x`, so it is onto. For a subspace
`K` with orthogonal projection `P`, the map `x ↦ ‖P x‖²` is the quadratic form `x ↦ ⟪P x, x⟫`
(`Submodule.norm_sq_starProjection_eq_inner`), so every nonzero value of it is regular
(`Submodule.isRegularValue_norm_sq_starProjection`). For `e ≠ 0`, every value of the linear
functional `x ↦ ⟪e, x⟫` is regular (`TauCeti.isRegularValue_inner_const_left`).
-/

public section

open scoped ContDiff Manifold RealInnerProductSpace

section Quadric

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The quadratic form `x ↦ ⟪A x, x⟫` is smooth. -/
theorem ContinuousLinearMap.contMDiff_inner_apply_self (A : E →L[ℝ] E) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun x : E ↦ ⟪A x, x⟫) :=
  (A.contDiff.inner ℝ contDiff_id).contMDiff

/-- Every nonzero value `c` of the quadratic form `x ↦ ⟪A x, x⟫` is a regular value: on the level,
the derivative `v ↦ ⟪A v, x⟫ + ⟪A x, v⟫` takes the value `2 c ≠ 0` at `x`, so it is a nonzero
linear functional and hence onto. -/
theorem ContinuousLinearMap.isRegularValue_inner_apply_self (A : E →L[ℝ] E) {c : ℝ} (hc : c ≠ 0) :
    IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (fun x : E ↦ ⟪A x, x⟫) c := by
  refine isRegularValue_iff.2 fun x hx ↦ ?_
  rw [isRegularPoint_iff_surjective_fderiv,
    (A.hasFDerivAt.inner ℝ (hasFDerivAt_id x) : HasFDerivAt (fun y ↦ ⟪A y, y⟫) _ x).fderiv]
  refine LinearMap.surjective_of_ne_zero (f := (_ : E →L[ℝ] ℝ).toLinearMap) fun h ↦ hc ?_
  have := LinearMap.congr_fun h x
  simp [fderivInnerCLM_apply, hx] at this
  linarith

end Quadric

namespace Submodule

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (K : Submodule ℝ E)
  [K.HasOrthogonalProjection]

/-- The squared norm of the orthogonal projection onto `K` is smooth. -/
theorem contMDiff_norm_sq_starProjection :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun x : E ↦ ‖K.starProjection x‖ ^ (2 : ℕ)) :=
  ((contDiff_norm_sq ℝ).comp K.starProjection.contDiff).contMDiff

/-- Every nonzero value of `x ↦ ‖P x‖²` is a regular value: `‖P x‖² = ⟪P x, x⟫` is the quadratic
form of `P`, whose nonzero values are regular. -/
theorem isRegularValue_norm_sq_starProjection {c : ℝ} (hc : c ≠ 0) :
    IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (fun x : E ↦ ‖K.starProjection x‖ ^ (2 : ℕ)) c := by
  rw [funext K.norm_sq_starProjection_eq_inner]
  exact K.starProjection.isRegularValue_inner_apply_self hc

end Submodule

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Every nonzero value of the squared norm on a real inner product space is a regular value:
the derivative `v ↦ 2 ⟪x, v⟫` at a point `x ≠ 0` is onto. -/
theorem isRegularValue_norm_sq {c : ℝ} (hc : c ≠ 0) :
    IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (fun x : E ↦ ‖x‖ ^ 2) c := by
  simpa [Submodule.starProjection_top] using
    (⊤ : Submodule ℝ E).isRegularValue_norm_sq_starProjection hc

/-- The squared distance to `c` is smooth. -/
theorem contMDiff_norm_sub_sq (c : E) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun x : E ↦ ‖x - c‖ ^ (2 : ℕ)) :=
  ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).contMDiff

/-- Every nonzero value of the squared distance to `c` is a regular value: it is the squared norm
composed with the translation `x ↦ x - c`, whose derivative is the identity. -/
theorem isRegularValue_norm_sub_sq (c : E) {a : ℝ} (ha : a ≠ 0) :
    IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (fun x : E ↦ ‖x - c‖ ^ (2 : ℕ)) a :=
  (isRegularValue_norm_sq ha).comp (g := fun x : E ↦ x - c)
    fun x _ ↦ isRegularPoint_sub_const c x

/-- The negated squared norm is smooth on the flat space. -/
theorem contMDiff_neg_norm_sq_model_space {k : ℕ∞ω} :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) k fun x : E ↦ -‖x‖ ^ 2 :=
  (contDiff_norm_sq ℝ).neg.contMDiff

/-- Every nonzero value of the negated squared norm on a real inner product space is a regular
value: its derivative at a point is the negation of that of the squared norm, which is onto at
every point of the level `‖x‖² = -c`. -/
theorem isRegularValue_neg_norm_sq {c : ℝ} (hc : c ≠ 0) :
    IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (fun x : E ↦ -‖x‖ ^ 2) c :=
  isRegularValue_neg_iff.2 (isRegularValue_norm_sq (neg_ne_zero.2 hc))

/-- The linear functional `x ↦ ⟪e, x⟫` is smooth. -/
theorem contMDiff_inner_const_left {k : ℕ∞ω} (e : E) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) k fun x : E ↦ ⟪e, x⟫ :=
  (innerSL ℝ e).contDiff.contMDiff

/-- For `e ≠ 0`, every value is a regular value of the linear functional `x ↦ ⟪e, x⟫`: its
derivative at every point is itself, which takes the value `‖e‖² ≠ 0` at `e`. -/
theorem isRegularValue_inner_const_left {e : E} (he : e ≠ 0) (a : ℝ) :
    IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (fun x : E ↦ ⟪e, x⟫) a := by
  refine isRegularValue_iff.2 fun x _ ↦ ?_
  rw [isRegularPoint_iff_surjective_fderiv, fderiv_inner_const_left,
    ContinuousLinearMap.surjective_iff_ne_zero]
  exact ne_of_apply_ne (· e) (by simpa [innerSL_apply_apply] using he)

/-- The negated squared distance to `c` is smooth. -/
theorem contMDiff_neg_norm_sub_sq (c : E) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun x : E ↦ -‖x - c‖ ^ (2 : ℕ)) :=
  ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).neg.contMDiff

/-- Every nonzero value of the negated squared distance to `c` is a regular value. -/
theorem isRegularValue_neg_norm_sub_sq (c : E) {a : ℝ} (ha : a ≠ 0) :
    IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (fun x : E ↦ -‖x - c‖ ^ (2 : ℕ)) a :=
  isRegularValue_neg_iff.2 (isRegularValue_norm_sub_sq c (neg_ne_zero.2 ha))

end TauCeti
