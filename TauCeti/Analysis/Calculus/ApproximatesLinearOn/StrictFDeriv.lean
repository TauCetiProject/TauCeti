/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Strictly differentiable maps approximate their derivative on small closed balls

A map with strict derivative `f'` at `a` approximates `f'` with any positive constant `ε` on a
neighbourhood of `a` (`HasStrictFDerivAt.approximates_deriv_on_nhds`). The Newton iteration on a
closed ball of radius `r` around `a` asks in addition that an error growing linearly in the radius,
`b r` for a given `b`, stays below the constant. Both hold on every small enough closed ball
(`HasStrictFDerivAt.exists_approximatesLinearOn_closedBall`).
-/

public section

open scoped NNReal

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {f' : E →L[𝕜] F} {a : E}

/-- **A strictly differentiable map approximates its derivative on small closed balls.** If `f` has
the strict derivative `f'` at `a`, then for every `ε > 0` and every real `b` there is a radius
`r > 0` such that `f` approximates `f'` with constant `ε` on the closed ball of radius `r` around
`a`, and `b r ≤ ε`. -/
theorem HasStrictFDerivAt.exists_approximatesLinearOn_closedBall (hf : HasStrictFDerivAt f f' a)
    {ε : ℝ≥0} (hε : 0 < ε) (b : ℝ) :
    ∃ r > 0, ApproximatesLinearOn f f' (Metric.closedBall a r) ε ∧ b * r ≤ ε := by
  obtain ⟨s, hs, hsf⟩ := hf.approximates_deriv_on_nhds (c := ε) (.inr hε)
  obtain ⟨r₁, hr₁, hrs⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hs
  obtain ⟨r₂, hr₂, hb⟩ := exists_pos_mul_lt (NNReal.coe_pos.2 hε) b
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂,
    hsf.mono_set ((Metric.closedBall_subset_closedBall (min_le_left _ _)).trans hrs), ?_⟩
  rcases le_or_gt 0 b with h | h
  · exact (mul_le_mul_of_nonneg_left (min_le_right _ _) h).trans hb.le
  · exact (mul_neg_of_neg_of_pos h (lt_min hr₁ hr₂)).le.trans ε.coe_nonneg
