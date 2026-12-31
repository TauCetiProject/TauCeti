/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.TangentCone.Defs
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Module

/-!
# Nearest points and the positive tangent cone

If `g` is a point at which the distance to `f` is least among the points of a set `s` in a normed
space, then moving from `g` along a vector `w` of the positive tangent cone `posTangentConeAt s g`
does not bring one closer to `f`, for steps of any length. This is the first-order necessary
condition for best approximation from a set that need not be convex; the norm need not be
differentiable. When the tangent cone contains a subspace `V`, it says that `0` is a best
approximation of `f - g` from `V`.

## Main results

* `TauCeti.norm_sub_le_norm_sub_sub_of_mem_posTangentConeAt`: the necessary condition.

## References

* D. Braess, *Nonlinear Approximation Theory*, Springer, 1986, Chapter III.
-/

public section

open Filter Topology
open scoped NNReal

namespace TauCeti

/-- Let `‖f - g‖ ≤ ‖f - u‖` for every `u ∈ s`. Then `‖f - g‖ ≤ ‖f - g - w‖` for every vector `w` of
the positive tangent cone of `s` at `g`. -/
theorem norm_sub_le_norm_sub_sub_of_mem_posTangentConeAt {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {s : Set E} {f g w : E} (h : ∀ u ∈ s, ‖f - g‖ ≤ ‖f - u‖)
    (hw : w ∈ posTangentConeAt s g) : ‖f - g‖ ≤ ‖f - g - w‖ := by
  obtain ⟨α, l, _, c, d, hd, hds, hcd⟩ := exists_fun_of_mem_tangentConeAt hw
  -- Pass to the limit in `‖f - g‖ ≤ ‖f - g - c n • d n‖ + ‖d n‖`.
  suffices hle : ∀ᶠ n in l, ‖f - g‖ ≤ ‖f - g - c n • d n‖ + ‖d n‖ by
    simpa using ge_of_tendsto ((tendsto_const_nhds.sub hcd).norm.add hd.norm) hle
  filter_upwards [hds] with n hn
  have hstep : ‖f - g‖ ≤ ‖f - g - d n‖ := by simpa [sub_sub] using h _ hn
  rcases le_total (c n) 1 with hc | hc
  · calc ‖f - g‖ ≤ ‖f - g - c n • d n‖ + ‖c n • d n‖ := norm_le_norm_sub_add _ _
      _ ≤ ‖f - g - c n • d n‖ + ‖d n‖ := by
          gcongr
          rw [NNReal.smul_def, norm_smul, NNReal.norm_eq]
          exact mul_le_of_le_one_left (norm_nonneg _) hc
  · -- `f - g - d n` lies on the segment from `f - g` to `f - g - c n • d n`.
    have hc' : (0 : ℝ) ≤ c n - 1 := sub_nonneg.2 hc
    have hcomb : (c n : ℝ) • (f - g - d n) =
        ((c n : ℝ) - 1) • (f - g) + (f - g - c n • d n) := by
      rw [NNReal.smul_def]
      module
    have hnorm := norm_add_le (((c n : ℝ) - 1) • (f - g)) (f - g - c n • d n)
    rw [← hcomb, norm_smul, norm_smul, NNReal.norm_eq, Real.norm_of_nonneg hc'] at hnorm
    have := mul_le_mul_of_nonneg_left hstep (c n).coe_nonneg
    linarith [norm_nonneg (d n)]

end TauCeti
