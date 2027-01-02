/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.LocalIsometry
public import TauCeti.LinearAlgebra.BilinearForm.Trace.Basic

/-!
# Traces and local isometries of nondegenerate metrics

Let `f : M → N` be a local isometry from a nondegenerate metric `g` to a nondegenerate metric `g'`,
of any signature. If a bilinear map `C'` on the tangent space at `f x` pulls back to `C` under
`df_x`, then `tr_{g'} C' = tr_g C`.

## Main results

* `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsLocalIsometry.traceOf_map`.
-/

public section

open scoped ContDiff Manifold

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric.IsLocalIsometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {g' : ContMDiffNondegenerateMetric (I := J) (M := N)} {f : M → N}

/-- A local isometry of nondegenerate metrics preserves traces: if a bilinear map `C'` at `f x`
pulls back to `C` at `x`, then `tr_{g'} C' = tr_g C`. -/
theorem traceOf_map (hf : g.IsLocalIsometry g' f) {W : Type*} [AddCommGroup W] [Module ℝ W] (x : M)
    {C : LinearMap.BilinMap ℝ (TangentSpace I x) W}
    {C' : LinearMap.BilinMap ℝ (TangentSpace J (f x)) W}
    (hC : ∀ v w, C' (mfderiv I J f x v) (mfderiv I J f x w) = C v w) :
    (g' (f x)).toBilinForm.traceOf (g'.nondegenerate (f x)) C' =
      (g x).toBilinForm.traceOf (g.nondegenerate x) C := by
  obtain ⟨e, he⟩ := hf.isInvertible_mfderiv x
  have he' (z : TangentSpace I x) : mfderiv I J f x z = e z := by
    rw [← he, ContinuousLinearEquiv.coe_coe]
  refine LinearMap.BilinForm.traceOf_eq_of_linearEquiv _ e.toLinearEquiv _ _ (fun v w ↦ ?_)
    fun v w ↦ ?_
  · simpa only [he', ContinuousLinearMap.toBilinForm_apply,
      ContinuousLinearEquiv.coe_toLinearEquiv] using hf.apply_mfderiv x v w
  · simpa only [he', ContinuousLinearEquiv.coe_toLinearEquiv] using hC v w

end TauCeti.Manifold.ContMDiffNondegenerateMetric.IsLocalIsometry
