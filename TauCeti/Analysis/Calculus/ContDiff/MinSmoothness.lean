/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# Strict differentiability at the minimal smoothness exponent

Over `ℝ` or `ℂ`, a map that is `C¹` at a point is strictly differentiable there. Over other
nontrivially normed fields, such as the `p`-adic numbers, this needs an analytic map. Mathlib's
exponent `minSmoothness 𝕜 1`, which is `1` in the first case and `ω` in the second, covers both
cases in one statement.

## Main results

* `TauCeti.minSmoothness_of_not_isRCLikeNormedField`: over a field other than `ℝ` and `ℂ`, the
  exponent `minSmoothness 𝕜 n` is `ω`.
* `ContDiffAt.hasStrictFDerivAt_fderiv_of_minSmoothness_le`: a map of smoothness at least
  `minSmoothness 𝕜 1` at a point is strictly differentiable there.
-/

public section

open scoped ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- Over a field other than `ℝ` and `ℂ`, the exponent `minSmoothness 𝕜 n` is `ω`. -/
theorem TauCeti.minSmoothness_of_not_isRCLikeNormedField (h : ¬ IsRCLikeNormedField 𝕜) (n : ℕ∞ω) :
    minSmoothness 𝕜 n = ω := by
  -- Mathlib does not expose the definition of `minSmoothness`, so argue from its lemmas.
  suffices h₀ : minSmoothness 𝕜 0 = ω from
    top_le_iff.1 (h₀.symm.trans_le (minSmoothness_monotone (by simp)))
  by_contra h₀
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.1 h₀
  -- A finite or infinite, but not analytic, value at `0` would give the value `∞` at `∞`.
  have h_infty : minSmoothness 𝕜 ∞ = ∞ := by
    rw [← zero_add (∞ : ℕ∞ω), minSmoothness_add, ← ha, ← WithTop.coe_add, add_top, zero_add]
  exact h (minSmoothness_eq_infty.1 h_infty).2

/-- A map of smoothness at least `minSmoothness 𝕜 1` at a point (so `C¹` over `ℝ` or `ℂ`, and
analytic otherwise) is strictly differentiable there. -/
theorem ContDiffAt.hasStrictFDerivAt_fderiv_of_minSmoothness_le
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {f : E → F} {x : E} {n : ℕ∞ω} (hf : ContDiffAt 𝕜 n f x) (hn : minSmoothness 𝕜 1 ≤ n) :
    HasStrictFDerivAt f (fderiv 𝕜 f x) x := by
  by_cases h : IsRCLikeNormedField 𝕜
  · let _ : RCLike 𝕜 := IsRCLikeNormedField.rclike 𝕜
    exact hf.hasStrictFDerivAt_fderiv
      (ENat.one_le_iff_ne_zero_withTop.1 (le_minSmoothness.trans hn))
  · rw [TauCeti.minSmoothness_of_not_isRCLikeNormedField h] at hn
    exact (hf.of_le hn).analyticAt.hasStrictFDerivAt
