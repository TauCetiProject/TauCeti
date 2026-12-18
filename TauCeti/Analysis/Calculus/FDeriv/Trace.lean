/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Topology.Algebra.Module.Trace
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Trace of the derivative

The divergence of a continuously differentiable vector field is continuous. In Euclidean
coordinates it is the sum of the diagonal partial derivatives.
-/

public section

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The trace of the derivative of a vector field `V` is continuous on a set where `V` is `C¹`. In
infinite dimension the trace is `0` by Mathlib's convention, so this is a constant. -/
theorem continuousOn_trace_fderiv {V : E → E} {s : Set E} (hV : ∀ x ∈ s, ContDiffAt ℝ 1 V x) :
    ContinuousOn (fun x => LinearMap.trace ℝ E (fderiv ℝ V x : E →ₗ[ℝ] E)) s := fun x hx =>
  (TauCeti.continuous_trace.continuousAt.comp
    ((hV x hx).fderiv_right (m := 0) le_rfl).continuousAt).continuousWithinAt

/-- **The divergence in Euclidean coordinates**: the trace of the derivative of a map
`f : ℝⁿ → ℝⁿ` is `∑ⱼ ∂ⱼ fⱼ`, the sum of the derivatives of its coordinates in the coordinate
directions. -/
theorem trace_fderiv_eq_sum_fderiv_apply_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {x : EuclideanSpace ℝ ι}
    (hf : DifferentiableAt ℝ f x) :
    LinearMap.trace ℝ _ (fderiv ℝ f x : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) =
      ∑ j, fderiv ℝ (fun y ↦ f y j) x (EuclideanSpace.single j 1) := by
  rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun ι ℝ)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hd : HasFDerivAt (fun y ↦ f y j) ((EuclideanSpace.proj j).comp (fderiv ℝ f x)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp x hf.hasFDerivAt
  rw [hd.fderiv]
  simp [EuclideanSpace.inner_single_left]

end TauCeti
