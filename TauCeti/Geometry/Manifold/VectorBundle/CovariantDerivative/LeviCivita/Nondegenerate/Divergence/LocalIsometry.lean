/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Divergence
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.LocalIsometry
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.LocalIsometry.BilinearTensor
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.LocalIsometry.Trace

/-!
# Naturality of divergences under local isometries

Let `f : M → N` be a local isometry from a nondegenerate metric `g` to a nondegenerate metric `g'`,
of any signature, with Levi-Civita connections `∇` and `∇'`, and let `b` and `b'` be fields of
bilinear forms with `b = f^* b'`. Then

`(div b')(df w) = (div b)(w)`.

This is the trace of the naturality of `∇b`. As there, only `b'` has to be assumed differentiable.

## Main results

* `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsLocalIsometry.divergenceBilinearTensor_mfderiv`:
  naturality of the divergence of a field of bilinear forms.

## References

* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press (1983),
  Chapter 3 (local isometries).
-/

public section

open Bundle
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
