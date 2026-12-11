/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Basic

/-!
# The mean value theorem in coordinates

Let `ι` be finite and let `f : (ι → ℝ) → ℝ` be differentiable at every point of the segment from
`x` to `y`. The mean value theorem along the segment gives a point `z` of it at which the
derivative of `f` takes `y - x` to `f y - f x`. In coordinates, `f y - f x` is the sum of the
partial derivatives `∂ᵢf(z)` times the coordinate differences `yᵢ - xᵢ`. Signs and enclosures of
the partial derivatives on the segment thus give signs and enclosures of `f y - f x`.

## Main results

* `TauCeti.exists_mem_segment_sub_eq_sum_fderiv_single`: the mean value theorem along a segment,
  with the increment as a sum over the coordinates.
-/

public section

namespace TauCeti

/-- **Mean value theorem along a segment, in coordinates.** If `f` is differentiable at every point
of the segment from `x` to `y`, then `f y - f x = ∑ ∂ᵢf(z) (yᵢ - xᵢ)` for some point `z` of the
segment. -/
theorem exists_mem_segment_sub_eq_sum_fderiv_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → ℝ} {x y : ι → ℝ} (hf : ∀ z ∈ segment ℝ x y, DifferentiableAt ℝ f z) :
    ∃ z ∈ segment ℝ x y, f y - f x = ∑ i, fderiv ℝ f z (Pi.single i 1) * (y i - x i) := by
  obtain ⟨z, hz, h⟩ := domain_mvt (fun z hz ↦ (hf z hz).hasFDerivAt.hasFDerivWithinAt)
    (convex_segment x y) (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  refine ⟨z, hz, (h.trans <| ContinuousLinearMap.apply_eq_sum_smul_single _ _).trans ?_⟩
  simp only [smul_eq_mul, Pi.sub_apply, mul_comm]

end TauCeti
