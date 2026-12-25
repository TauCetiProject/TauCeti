/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.OpensModelSpace

/-!
# A Riemannian metric in coordinates, as a field of bilinear forms

For a smooth Riemannian metric `g` on a manifold `M` modelled on a real normed space `E` and a map
`ψ : E → M`, for instance the inverse of a chart, this file defines the pullback of `g` along `ψ` as
a field of real bilinear forms on `E`. The map `ψ` need not be smooth or an immersion everywhere, so
this is not a metric on `E` in general; compare `Bundle.ContMDiffRiemannianMetric.pullback`.

## Main definitions

* `Bundle.ContMDiffRiemannianMetric.coordinateForm`: the metric read in the coordinates given by
  `ψ`.

## Main results

* `Bundle.ContMDiffRiemannianMetric.coordinateForm_comp_apply`: the change of coordinates.
* `Bundle.ContMDiffRiemannianMetric.contDiffAt_coordinateForm`: the field is smooth where `ψ` is.
-/

public section

noncomputable section

open Bundle Function
open scoped ContDiff Manifold Topology

namespace Bundle.ContMDiffRiemannianMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))

/-- The metric `g` read in the coordinates given by a map `ψ : E → M`: at `w`, the real bilinear
form `(u, v) ↦ g(dψ_w u, dψ_w v)` on `E`. For a chart `e` one takes `ψ = e.symm`. -/
def coordinateForm (ψ : E → M) (w : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  ContinuousLinearMap.pullbackBilinL (V := E) (W := E) (G := ℝ)
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ w) (g.inner (ψ w))

/-- The value of the metric in the coordinates given by `ψ`. -/
theorem coordinateForm_apply (ψ : E → M) (w u v : E) :
    g.coordinateForm ψ w u v = g.inner (ψ w) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ w u)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ w v) :=
  ContinuousLinearMap.pullbackBilinL_apply (V := E) (W := E) _ _ u v

/-- The metric in coordinates is symmetric. -/
theorem coordinateForm_comm (ψ : E → M) (w u v : E) :
    g.coordinateForm ψ w u v = g.coordinateForm ψ w v u := by
  rw [coordinateForm_apply, coordinateForm_apply]
  exact g.symm _ _ _

/-- The metric in coordinates is positive definite where `ψ` is an immersion. -/
theorem coordinateForm_apply_self_pos {ψ : E → M} {w : E}
    (hψ : Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ w)) {v : E} (hv : v ≠ 0) :
    0 < g.coordinateForm ψ w v v := by
  rw [coordinateForm_apply]
  exact g.pos _ _ fun h ↦ hv (hψ (h.trans (map_zero _).symm))

/-- The metric in coordinates near `w` depends only on `ψ` near `w`. -/
theorem _root_.Filter.EventuallyEq.coordinateForm {ψ ψ' : E → M} {w : E} (h : ψ =ᶠ[𝓝 w] ψ') :
    g.coordinateForm ψ =ᶠ[𝓝 w] g.coordinateForm ψ' := by
  filter_upwards [h.eventuallyEq_nhds] with y hy
  ext u v
  rw [coordinateForm_apply, coordinateForm_apply, hy.mfderiv_eq, hy.eq_of_nhds]
  -- What remains are casts between equal tangent spaces of `M`, all of which are `E`.
  rfl

/-- **Change of coordinates.** The metric read through `ψ ∘ φ` is the metric read through `ψ`,
evaluated at `φ w` on the images of the vectors under the differential of `φ`. -/
theorem coordinateForm_comp_apply {ψ : E → M} {φ : E → E} {φ' : E →L[ℝ] E} {w : E}
    (hψ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) ψ (φ w)) (hφ : HasFDerivAt φ φ' w) (u v : E) :
    g.coordinateForm (ψ ∘ φ) w u v = g.coordinateForm ψ (φ w) (φ' u) (φ' v) := by
  have h : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (ψ ∘ φ) w =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ (φ w)).comp φ' := by
    rw [mfderiv_comp w hψ hφ.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, hφ.fderiv]
    -- The derivative of a map of model spaces is stated through the identification of the tangent
    -- spaces of `E` with `E`, which is the identity.
    rfl
  rw [coordinateForm_apply, coordinateForm_apply, h]
  -- Both sides evaluate `(mfderiv ψ (φ w)).comp φ'`, once as a composite and once in two steps.
  rfl

/-- The metric read through a smooth map is a smooth field of bilinear forms. -/
theorem contDiffAt_coordinateForm {ψ : E → M} {w : E}
    (hψ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ψ w) : ContDiffAt ℝ ∞ (g.coordinateForm ψ) w :=
  (TauCeti.Manifold.contMDiffAt_section_model_space_iff.1
    (contMDiffAt_bilinearForm_pullback (n := ∞) (g.contMDiff (ψ w)) hψ)).congr_of_eventuallyEq
      (.of_eq (funext fun x ↦ by ext u v; exact g.coordinateForm_apply ψ x u v))

/-- The derivative of a value of the metric in coordinates, through the derivative of the field of
bilinear forms. -/
theorem hasFDerivAt_coordinateForm_apply {ψ : E → M} {w : E}
    (h : DifferentiableAt ℝ (g.coordinateForm ψ) w) (u v : E) :
    HasFDerivAt (𝕜 := ℝ) (fun y ↦ g.coordinateForm ψ y u v)
      (((fderiv ℝ (g.coordinateForm ψ) w).flip u).flip v) w :=
  ((h.hasFDerivAt.clm_apply (hasFDerivAt_const u w)).clm_apply (hasFDerivAt_const v w)).congr_fderiv
    (by ext; simp)

end Bundle.ContMDiffRiemannianMetric
