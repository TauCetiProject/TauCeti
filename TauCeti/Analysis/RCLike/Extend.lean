/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Extend

/-!
# Real functionals on `ℝ` or `ℂ` as real projections

On an `RCLike` field `𝕜`, every continuous real-linear functional `L` is a real projection
`z ↦ re (w * z)`. The scalar `w` is the value at `1` of the `𝕜`-linear extension
`StrongDual.extendRCLike L`. This reduces statements about all real functionals on `𝕜` to the
projections `z ↦ re (w * z)`.

## Main results

* `StrongDual.re_extendRCLike_one_mul`: `re (L.extendRCLike 1 * z) = L z`.
-/

public section

/-- A continuous real functional `L` on `𝕜 = ℝ` or `ℂ` is the real projection `z ↦ re (w * z)`,
where `w` is the value at `1` of its `𝕜`-linear extension. As a simp lemma it has high priority, so
that it applies before `RCLike.mul_re` expands the product. -/
@[simp high]
theorem StrongDual.re_extendRCLike_one_mul {𝕜 : Type*} [RCLike 𝕜] (L : StrongDual ℝ 𝕜) (z : 𝕜) :
    RCLike.re (StrongDual.extendRCLike (𝕜 := 𝕜) L 1 * z) = L z := by
  have h := Dual.apply_one_mul_eq (StrongDual.extendRCLike (𝕜 := 𝕜) L).toLinearMap z
  simp only [ContinuousLinearMap.coe_coe] at h
  rw [h, StrongDual.re_extendRCLike_apply]
