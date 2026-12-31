/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.RCLike.Lemmas
import TauCeti.Analysis.Convex.RCLike

/-!
# Worked example: convexity in `ℂ` over `ℂ`

Convexity over `ℂ`, ordered by `ComplexOrder`, only uses combinations with coefficients that are
nonnegative reals, so it is real convexity (Mathlib's `convex_RCLike_iff_convex_real`), and segments
over `ℂ` are real segments (`TauCeti.segment_RCLike_eq_segment_real`). In `ℂ` as a space over
itself:

* the closed unit disc is convex over `ℂ` (`TauCeti.ComplexConvexityExamples.convex_closedBall`);
* the unit circle is not, since `0` lies on the segment from `1` to `-1`
  (`TauCeti.ComplexConvexityExamples.not_convex_sphere`);
* the closed unit disc is not closed under complex affine combinations: the combination
  `(1 + i) • 1 + (-i) • (-1) = 1 + 2 i` of two of its points lies outside it
  (`TauCeti.ComplexConvexityExamples.smul_add_smul_notMem_closedBall`). Convexity read as closure
  under all complex affine combinations would make the disc fail to be convex.
-/

public section

open Complex Metric
open scoped ComplexOrder

namespace TauCeti.ComplexConvexityExamples

/-- The closed unit disc of `ℂ` is convex over `ℂ`. -/
theorem convex_closedBall : Convex ℂ (closedBall (0 : ℂ) 1) :=
  convex_RCLike_iff_convex_real.mpr (_root_.convex_closedBall 0 1)

/-- The unit circle of `ℂ` is not convex over `ℂ`: the segment over `ℂ` from `1` to `-1` passes
through `0`. -/
theorem not_convex_sphere : ¬Convex ℂ (sphere (0 : ℂ) 1) := fun h ↦ by
  have h0 : (0 : ℂ) ∈ segment ℂ 1 (-1) := by
    rw [segment_RCLike_eq_segment_real]
    exact ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  simpa using h.segment_subset (by simp) (by simp) h0

/-- The closed unit disc of `ℂ` is not closed under complex affine combinations: the coefficients
`1 + i` and `-i` sum to `1`, and the combination `(1 + i) • 1 + (-i) • (-1) = 1 + 2 i` of the
points `1` and `-1` of the disc lies outside it. -/
theorem smul_add_smul_notMem_closedBall :
    (1 + I) + (-I) = 1 ∧ (1 + I) • (1 : ℂ) + (-I) • (-1 : ℂ) ∉ closedBall (0 : ℂ) 1 := by
  refine ⟨by ring, fun h ↦ ?_⟩
  have him := abs_im_le_norm ((1 + I) • (1 : ℂ) + (-I) • (-1 : ℂ))
  rw [mem_closedBall, dist_zero_right] at h
  norm_num at him h
  linarith

end TauCeti.ComplexConvexityExamples
