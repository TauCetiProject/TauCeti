/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Divergence
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.LocalIsometry
import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.LocalIsometry.Trace

/-!
# Naturality of divergences under local isometries

Let `f : M → N` be a local isometry from a nondegenerate metric `g` to a nondegenerate metric `g'`,
of any signature, with Levi-Civita connections `∇` and `∇'`, and let `b` and `b'` be fields of
bilinear forms with `b = f^* b'`. Then

`(∇'_{df v} b')(df u, df w) = (∇_v b)(u, w)` and `(div b')(df w) = (div b)(w)`.

Only `b'` has to be assumed differentiable. Conversely `b` can be differentiable where `b'` is not:
for the inclusion of `[0, ∞)` in `ℝ` and `b' = |t| dt²` this happens at `0`.

## Main results

In the namespace `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsLocalIsometry`:

* `derivBilinearTensor_mfderiv`: naturality of the covariant derivative of a field of bilinear
  forms.
* `divergenceBilinearTensor_mfderiv`: naturality of the divergence.

## References

* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press (1983),
  Chapter 3 (local isometries).
-/

public section

open Bundle FiberBundle VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric.IsLocalIsometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {g' : ContMDiffNondegenerateMetric (I := J) (M := N)} {f : M → N}
  {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
  {cov' : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
  {x : M} {b : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
  {b' : (y : N) → TangentSpace J y →L[ℝ] TangentSpace J y →L[ℝ] ℝ}

/-- **Naturality of the covariant derivative of a field of bilinear forms** under local isometries:
if `b = f^* b'` near `x` and `b'` is differentiable at `f x`, then
`(∇'_{df v} b')(df u, df w) = (∇_v b)(u, w)`. -/
theorem derivBilinearTensor_mfderiv (hf : g.IsLocalIsometry g' f)
    (h : g.IsLeviCivitaConnection cov) (h' : g'.IsLeviCivitaConnection cov')
    (hbb' : ∀ᶠ y in 𝓝 x, ∀ v w : TangentSpace I y,
      b' (f y) (mfderiv I J f y v) (mfderiv I J f y w) = b y v w)
    (hb' : ∀ ⦃σ τ : Π y : N, TangentSpace J y⦄, MDiffAt (T% σ) (f x) → MDiffAt (T% τ) (f x) →
      MDiffAt (fun y ↦ b' y (σ y) (τ y)) (f x)) (u w v : TangentSpace I x) :
    cov'.derivBilinearTensor b' (f x) (mfderiv I J f x u) (mfderiv I J f x w)
      (mfderiv I J f x v) = cov.derivBilinearTensor b x u w v := by
  have hb ⦃σ τ : Π y : M, TangentSpace I y⦄ (hσ : MDiffAt (T% σ) x) (hτ : MDiffAt (T% τ) x) :
      MDiffAt (fun y ↦ b y (σ y) (τ y)) x :=
    (mdifferentiableAt_apply₂_mfderiv (hf.contMDiff.contMDiffAt.of_le (by simp)) hb' hσ
      hτ).congr_of_eventuallyEq (hbb'.mono fun y hy ↦ (hy _ _).symm)
  have hx := hbb'.self_of_nhds
  -- Realize `df u` and `df w` by vector fields on `N` and `u` and `w` by their pullbacks.
  let U : Π y : N, TangentSpace J y := extend F (mfderiv I J f x u)
  let W : Π y : N, TangentSpace J y := extend F (mfderiv I J f x w)
  have hU : MDiffAt (T% U) (f x) := mdifferentiableAt_extend J F _
  have hW : MDiffAt (T% W) (f x) := mdifferentiableAt_extend J F _
  have hUx : U (f x) = mfderiv I J f x u := extend_apply_self F _
  have hWx : W (f x) = mfderiv I J f x w := extend_apply_self F _
  have hUu : mpullback I J f U x = u := by
    rw [mpullback_apply, hUx, (hf.isInvertible_mfderiv x).inverse_apply_self]
  have hWw : mpullback I J f W x = w := by
    rw [mpullback_apply, hWx, (hf.isInvertible_mfderiv x).inverse_apply_self]
  have hcomp : (fun y ↦ b y (mpullback I J f U y) (mpullback I J f W y)) =ᶠ[𝓝 x]
      (fun z ↦ b' z (U z) (W z)) ∘ f := hbb'.mono fun y hy ↦ by
    dsimp only
    rw [← hy, hf.mfderiv_apply_mpullback, hf.mfderiv_apply_mpullback, Function.comp_apply]
  have h₁ := cov.derivBilinearTensor_apply hb (hf.mdifferentiableAt_mpullback hU)
    (hf.mdifferentiableAt_mpullback hW) v
  have h₂ := cov'.derivBilinearTensor_apply hb' hU hW (mfderiv I J f x v)
  rw [hcomp.mvfderiv_eq,
    mvfderiv_comp_apply x (hb' hU hW) (hf.contMDiff.mdifferentiableAt (by simp)),
    ← hx (cov _ x v), ← hx (mpullback I J f U x),
    hf.mfderiv_apply_mpullback_of_isLeviCivitaConnection h h' hU,
    hf.mfderiv_apply_mpullback_of_isLeviCivitaConnection h h' hW,
    hf.mfderiv_apply_mpullback, hf.mfderiv_apply_mpullback, ← h₂, hUu, hWw, hUx, hWx] at h₁
  exact h₁.symm

/-- **Naturality of the divergence of a field of bilinear forms** under local isometries: if
`b = f^* b'` near `x` and `b'` is differentiable at `f x`, then `(div b')(df w) = (div b)(w)`. -/
theorem divergenceBilinearTensor_mfderiv (hf : g.IsLocalIsometry g' f)
    (h : g.IsLeviCivitaConnection cov) (h' : g'.IsLeviCivitaConnection cov')
    (hbb' : ∀ᶠ y in 𝓝 x, ∀ v w : TangentSpace I y,
      b' (f y) (mfderiv I J f y v) (mfderiv I J f y w) = b y v w)
    (hb' : ∀ ⦃σ τ : Π y : N, TangentSpace J y⦄, MDiffAt (T% σ) (f x) → MDiffAt (T% τ) (f x) →
      MDiffAt (fun y ↦ b' y (σ y) (τ y)) (f x)) (w : TangentSpace I x) :
    g'.divergenceBilinearTensor cov' b' (f x) (mfderiv I J f x w) =
      g.divergenceBilinearTensor cov b x w := by
  rw [divergenceBilinearTensor_apply, divergenceBilinearTensor_apply]
  exact hf.traceOf_map x fun u v ↦ by
    simpa only [LinearMap.comp_apply, LinearMap.flip_apply,
      ContinuousLinearMap.coeLM_apply, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply] using
      hf.derivBilinearTensor_mfderiv h h' hbb' hb' u w v

end TauCeti.Manifold.ContMDiffNondegenerateMetric.IsLocalIsometry
