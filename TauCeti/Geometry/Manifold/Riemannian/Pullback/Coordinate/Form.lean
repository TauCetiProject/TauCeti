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

For a `C^n` Riemannian metric `g` on a manifold `M` and a map `ψ : V → M` from a real normed space,
for instance the inverse of a chart or a parametrized submanifold, this file defines the pullback of
`g` along `ψ` as a field of real bilinear forms on `V`. The map `ψ` need not be smooth or an
immersion everywhere, so this is not a metric on `V` in general; compare
`Bundle.ContMDiffRiemannianMetric.pullback`.

## Main definitions

* `Bundle.ContMDiffRiemannianMetric.coordinateForm`: the metric read in the coordinates given by
  `ψ`.

## Main results

* `Bundle.ContMDiffRiemannianMetric.coordinateForm_comp_apply`: the change of coordinates.
* `Bundle.ContMDiffRiemannianMetric.coordinateForm_comp_of_inner_eq`: a map preserving the inner
  products at a point preserves the metric read in coordinates.
* `Bundle.ContMDiffRiemannianMetric.contDiffAt_coordinateForm`: the field is `C^n` where `ψ` is
  `C^(n+1)`.
-/

public section

noncomputable section

open Bundle Function
open scoped ContDiff Manifold Topology

namespace Bundle.ContMDiffRiemannianMetric

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ F H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J 1 M] {n : ℕ∞ω}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  (g : ContMDiffRiemannianMetric J n F (fun x : M ↦ TangentSpace J x))

/-- The metric `g` read in the coordinates given by a map `ψ : V → M`: at `w`, the real bilinear
form `(u, v) ↦ g(dψ_w u, dψ_w v)` on `V`. For a chart `e` one takes `ψ = e.symm`. -/
def coordinateForm (ψ : V → M) (w : V) : V →L[ℝ] V →L[ℝ] ℝ :=
  ContinuousLinearMap.pullbackBilinL (V := F) (W := V) (G := ℝ)
    (mfderiv 𝓘(ℝ, V) J ψ w) (g.inner (ψ w))

/-- The value of the metric in the coordinates given by `ψ`. -/
theorem coordinateForm_apply (ψ : V → M) (w u v : V) :
    g.coordinateForm ψ w u v = g.inner (ψ w) (mfderiv 𝓘(ℝ, V) J ψ w u)
      (mfderiv 𝓘(ℝ, V) J ψ w v) :=
  ContinuousLinearMap.pullbackBilinL_apply (V := F) (W := V) _ _ u v

/-- The metric in coordinates is symmetric. -/
theorem coordinateForm_comm (ψ : V → M) (w u v : V) :
    g.coordinateForm ψ w u v = g.coordinateForm ψ w v u := by
  rw [coordinateForm_apply, coordinateForm_apply]
  exact g.symm _ _ _

/-- The metric in coordinates is positive definite where `ψ` is an immersion. -/
theorem coordinateForm_apply_self_pos {ψ : V → M} {w : V}
    (hψ : Injective (mfderiv 𝓘(ℝ, V) J ψ w)) {v : V} (hv : v ≠ 0) :
    0 < g.coordinateForm ψ w v v := by
  rw [coordinateForm_apply]
  exact g.pos _ _ fun h ↦ hv (hψ (h.trans (map_zero _).symm))

/-- The metric in coordinates near `w` depends only on `ψ` near `w`. -/
theorem _root_.Filter.EventuallyEq.coordinateForm {ψ ψ' : V → M} {w : V} (h : ψ =ᶠ[𝓝 w] ψ') :
    g.coordinateForm ψ =ᶠ[𝓝 w] g.coordinateForm ψ' := by
  filter_upwards [h.eventuallyEq_nhds] with y hy
  ext u v
  rw [coordinateForm_apply, coordinateForm_apply, hy.mfderiv_eq, hy.eq_of_nhds]
  -- What remains are casts between equal tangent spaces of `M`, all of which are `F`.
  rfl

/-- **Change of coordinates.** The metric read through `ψ ∘ φ` is the metric read through `ψ`,
evaluated at `φ w` on the images of the vectors under the differential of `φ`. -/
theorem coordinateForm_comp_apply {ψ : V → M} {φ : W → V} {φ' : W →L[ℝ] V} {w : W}
    (hψ : MDifferentiableAt 𝓘(ℝ, V) J ψ (φ w)) (hφ : HasFDerivAt φ φ' w) (u v : W) :
    g.coordinateForm (ψ ∘ φ) w u v = g.coordinateForm ψ (φ w) (φ' u) (φ' v) := by
  have h : mfderiv 𝓘(ℝ, W) J (ψ ∘ φ) w =
      (mfderiv 𝓘(ℝ, V) J ψ (φ w)).comp φ' := by
    rw [mfderiv_comp w hψ hφ.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, hφ.fderiv]
    -- The derivative of a map of model spaces is stated through the identification of the tangent
    -- spaces of `W` and `V` with `W` and `V`, which is the identity.
    rfl
  rw [coordinateForm_apply, coordinateForm_apply, h]
  -- Both sides evaluate `(mfderiv ψ (φ w)).comp φ'`, once as a composite and once in two steps.
  rfl

variable {g} in
/-- If the differential of `f` at `ψ w` carries the inner product of `g` to that of `h`, then `h`
read through `f ∘ ψ` is `g` read through `ψ`, at `w`. -/
theorem coordinateForm_comp_of_inner_eq {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {H' : Type*} [TopologicalSpace H'] {J' : ModelWithCorners ℝ F' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J' 1 N] {n' : ℕ∞ω}
    {h : ContMDiffRiemannianMetric J' n' F' (fun y : N ↦ TangentSpace J' y)}
    {f : M → N} {ψ : V → M} {w : V} (hψ : MDifferentiableAt 𝓘(ℝ, V) J ψ w)
    (hinner : ∀ u v : TangentSpace J (ψ w),
      h.inner (f (ψ w)) (mfderiv J J' f (ψ w) u) (mfderiv J J' f (ψ w) v) =
        g.inner (ψ w) u v) :
    h.coordinateForm (f ∘ ψ) w = g.coordinateForm ψ w := by
  have hf : MDifferentiableAt J J' f (ψ w) := by
    let : RiemannianBundle (fun x : M ↦ TangentSpace J x) := ⟨g.toRiemannianMetric⟩
    let : RiemannianBundle (fun y : N ↦ TangentSpace J' y) := ⟨h.toRiemannianMetric⟩
    exact TauCeti.mdifferentiableAt_of_inner_mfderiv fun v ↦ hinner v v
  ext u v
  have hd (a : V) : mfderiv 𝓘(ℝ, V) J' (f ∘ ψ) w a =
      mfderiv J J' f (ψ w) (mfderiv 𝓘(ℝ, V) J ψ w a) := mfderiv_comp_apply w hf hψ a
  rw [coordinateForm_apply, coordinateForm_apply, hd, hd]
  exact hinner _ _

/-- A `C^n` metric read through a map that is `C^(n+1)` at `w` is a field of bilinear forms that is
`C^n` at `w`. -/
theorem contDiffAt_coordinateForm {ψ : V → M} {w : V}
    (hψ : ContMDiffAt 𝓘(ℝ, V) J (n + 1) ψ w) : ContDiffAt ℝ n (g.coordinateForm ψ) w :=
  (TauCeti.Manifold.contMDiffAt_section_model_space_iff.1
    (g.contMDiffAt_pullback hψ)).contDiffAt.congr_of_eventuallyEq
      (.of_eq (funext fun x ↦ by ext u v; exact g.coordinateForm_apply ψ x u v))

end Bundle.ContMDiffRiemannianMetric
