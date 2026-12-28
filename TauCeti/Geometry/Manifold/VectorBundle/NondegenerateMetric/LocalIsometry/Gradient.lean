/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Gradient
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.LocalIsometry

/-!
# Gradients and local isometries of nondegenerate metrics

Let `f : M → N` be a local isometry from a nondegenerate metric `g` to a nondegenerate metric `g'`,
of any signature. For a function `u` on `N`, the gradient of `u ∘ f` is the pullback of the gradient
of `u`: `df_x (grad (u ∘ f)) = grad u` at `f x`. Hence the Hessians agree, in the form
`df_x (∇_v grad (u ∘ f)) = ∇'_{df_x v} grad u` for Levi-Civita connections `∇` of `g` and `∇'` of
`g'`.

## Main results

In the namespace `TauCeti.Manifold.ContMDiffNondegenerateMetric`:

* `IsLocalIsometry.mfderiv_gradient_comp` and `IsLocalIsometry.mfderiv_cov_gradient_comp`:
  naturality of the gradient and of its covariant derivative.
-/

public section

open Bundle Manifold VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

namespace IsLocalIsometry

variable {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {g' : ContMDiffNondegenerateMetric (I := J) (M := N)} {f : M → N} {u : N → ℝ}

/-- The gradient is natural under local isometries: `df_x (grad (u ∘ f)) = grad u` at `f x`. -/
theorem mfderiv_gradient_comp (hf : g.IsLocalIsometry g' f) {x : M} (hu : MDiffAt u (f x)) :
    mfderiv I J f x (g.gradient (u ∘ f) x) = g'.gradient u (f x) := by
  rw [eq_gradient_iff]
  intro w
  obtain ⟨w, rfl⟩ := (hf.isInvertible_mfderiv x).surjective w
  rw [hf.apply_mfderiv, apply_gradient_left,
    mvfderiv_comp_apply x hu (hf.contMDiff.mdifferentiableAt (by simp))]

/-- For a function `u` differentiable along the image of a local isometry `f`, the gradient of
`u ∘ f` is the pullback of the gradient of `u`. -/
theorem gradient_comp (hf : g.IsLocalIsometry g' f) (hu : ∀ x, MDiffAt u (f x)) :
    g.gradient (u ∘ f) = mpullback I J f (g'.gradient u) :=
  funext fun x ↦ (hf.isInvertible_mfderiv x).injective <| by
    rw [hf.mfderiv_gradient_comp (hu x), hf.mfderiv_apply_mpullback]

/-- The covariant derivative of the gradient is natural under local isometries:
`df_x (∇_v (grad (u ∘ f))) = ∇'_{df_x v} (grad u)`. Only the differentiability of `u` at the points
`f y` for `y` near `x`, and that of `grad u` at `f x`, is needed. -/
theorem mfderiv_cov_gradient_comp (hf : g.IsLocalIsometry g' f)
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    {cov' : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    (h : g.IsLeviCivitaConnection cov) (h' : g'.IsLeviCivitaConnection cov')
    {x : M} (hu : ∀ᶠ y in 𝓝 x, MDiffAt u (f y)) (hG : MDiffAt (T% (g'.gradient u)) (f x))
    (v : TangentSpace I x) :
    mfderiv I J f x (cov (g.gradient (u ∘ f)) x v) =
      cov' (g'.gradient u) (f x) (mfderiv I J f x v) := by
  have heq : g.gradient (u ∘ f) =ᶠ[𝓝 x] mpullback I J f (g'.gradient u) :=
    hu.mono fun y hy ↦ (hf.isInvertible_mfderiv y).injective <| by
      rw [hf.mfderiv_gradient_comp hy, hf.mfderiv_apply_mpullback]
  have hpull := hf.mdifferentiableAt_mpullback hG
  have hgrad : MDiffAt (T% (g.gradient (u ∘ f))) x :=
    hpull.congr_of_eventuallyEq (heq.mono fun y hy ↦ by simp only [hy])
  rw [cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hgrad hpull Filter.univ_mem heq,
    hf.mfderiv_apply_mpullback_of_isLeviCivitaConnection h h' hG]

end IsLocalIsometry

end TauCeti.Manifold.ContMDiffNondegenerateMetric
