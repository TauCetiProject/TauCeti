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

Let `ι` be finite and let `f : (ι → ℝ) → ℝ` have the derivative `A z` within the segment from `x`
to `y` at every point `z` of the segment. The mean value theorem along the segment gives a point
`z` of it at which `A z` takes `y - x` to `f y - f x`. In coordinates, `f y - f x` is the sum of the
values `A z (Pi.single i 1)` times the coordinate differences `yᵢ - xᵢ`; when `f` is differentiable
at `z` and `A z` is its derivative there, these values are the partial derivatives `∂ᵢf(z)`. If
`x ≤ y` and `A z (Pi.single i 1) ≥ 0` for every `z` on the segment and every `i`, then
`f y - f x ≥ 0`. For arbitrary `x, y`, if each `D i` encloses the values `A z (Pi.single i 1)` on
the segment, then `f y - f x` is a sum `∑ aᵢ (yᵢ - xᵢ)` with `aᵢ ∈ D i` for every `i`.

## Main results

* `TauCeti.exists_mem_segment_sub_eq_sum_apply_single_mul`: the mean value theorem along a segment,
  with the increment as a sum over the coordinates.
-/

public section

namespace TauCeti

/-- **Mean value theorem along a segment, in coordinates.** If `f` has the derivative `A z` within
the segment from `x` to `y` at every point `z` of the segment, then
`f y - f x = ∑ A z (Pi.single i 1) (yᵢ - xᵢ)` for some point `z` of the segment. -/
theorem exists_mem_segment_sub_eq_sum_apply_single_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → ℝ} {A : (ι → ℝ) → (ι → ℝ) →L[ℝ] ℝ} {x y : ι → ℝ}
    (hf : ∀ z ∈ segment ℝ x y, HasFDerivWithinAt f (A z) (segment ℝ x y) z) :
    ∃ z ∈ segment ℝ x y, f y - f x = ∑ i, A z (Pi.single i 1) * (y i - x i) := by
  obtain ⟨z, hz, h⟩ := domain_mvt hf (convex_segment x y) (left_mem_segment ℝ x y)
    (right_mem_segment ℝ x y)
  refine ⟨z, hz, (h.trans <| ContinuousLinearMap.apply_eq_sum_smul_single _ _).trans ?_⟩
  simp only [smul_eq_mul, Pi.sub_apply, mul_comm]

end TauCeti
