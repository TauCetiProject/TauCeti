/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The mean value inequality on short segments in a set

A function which is `C¹` within a set `s` at a point `x` need not be Lipschitz on `s` near `x`:
nearby points of `s` may only be joined in `s` by long paths. On the segments contained in `s` and
close to `x`, however, its increments are bounded by a fixed multiple of the length
(`ContDiffWithinAt.exists_norm_sub_le_of_segment_subset`). So the function is Lipschitz near `x` as
soon as nearby points are joined in `s` by polygonal paths of comparable length. For convex `s` this
is Mathlib's `ContDiffWithinAt.exists_lipschitzOnWith`.
-/

public section

open Filter Metric Set Topology
open scoped NNReal

/-- **The mean value inequality on short segments.** A function which is `C¹` within `s` at `x` has
increments bounded by `M ‖d - c‖` over the segments `[c, d]` contained in `s` and close to `x`. -/
theorem ContDiffWithinAt.exists_norm_sub_le_of_segment_subset {𝕜 E F : Type*}
    [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {s : Set E} {x : E}
    (hf : ContDiffWithinAt 𝕜 1 f s x) : ∃ M : ℝ≥0, ∃ r > 0, ∀ c d : E,
      segment ℝ c d ⊆ s ∩ ball x r → ‖f d - f c‖ ≤ M * ‖d - c‖ := by
  obtain ⟨u, hu, -, f', hf', hcont⟩ :=
    (contDiffWithinAt_succ_iff_hasFDerivWithinAt (n := 0) (by simp)).1 (by simpa using hf)
  have hM : ∀ᶠ y in 𝓝[insert x s] x, ‖f' y‖₊ ≤ ‖f' x‖₊ + 1 :=
    (hcont.continuousWithinAt.mono_of_mem_nhdsWithin hu).nnNorm.eventually_le_const
      (lt_add_one _)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (eventually_nhdsWithin_iff.1 (hM.and (eventually_mem_set.2 hu)))
  have hmem {c d : E} (h : segment ℝ c d ⊆ s ∩ ball x r) {y : E} (hy : y ∈ segment ℝ c d) :=
    hball y (h hy).2 (mem_insert_of_mem x (h hy).1)
  exact ⟨‖f' x‖₊ + 1, r, hr, fun c d h ↦
    (convex_segment c d).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun y hy ↦ (hf' y (hmem h hy).2).mono fun z hz ↦ (hmem h hz).2)
      (fun y hy ↦ NNReal.coe_le_coe.2 (hmem h hy).1) (left_mem_segment ℝ c d)
      (right_mem_segment ℝ c d)⟩
