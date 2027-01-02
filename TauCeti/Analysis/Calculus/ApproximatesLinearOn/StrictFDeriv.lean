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
neighbourhood of `a` (`HasStrictFDerivAt.approximates_deriv_on_nhds`). In particular it does so on
the closed ball of radius `r` around `a` for every radius `r` close enough to `0`
(`HasStrictFDerivAt.eventually_approximatesLinearOn_closedBall`), which is the form the Newton
iteration on a closed ball uses.
-/

public section

open Filter
open scoped NNReal Topology

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {f' : E →L[𝕜] F} {a : E}

/-- **A strictly differentiable map approximates its derivative on small closed balls.** If `f` has
the strict derivative `f'` at `a`, then for every `ε > 0` and every radius `r` close enough to `0`,
`f` approximates `f'` with constant `ε` on the closed ball of radius `r` around `a`. (For `r < 0`
the ball is empty.) -/
theorem HasStrictFDerivAt.eventually_approximatesLinearOn_closedBall
    (hf : HasStrictFDerivAt f f' a) {ε : ℝ≥0} (hε : 0 < ε) :
    ∀ᶠ r in 𝓝 (0 : ℝ), ApproximatesLinearOn f f' (Metric.closedBall a r) ε := by
  obtain ⟨s, hs, hsf⟩ := hf.approximates_deriv_on_nhds (c := ε) (.inr hε)
  obtain ⟨r₁, hr₁, hrs⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hs
  filter_upwards [gt_mem_nhds hr₁] with r hr
  exact hsf.mono_set ((Metric.closedBall_subset_closedBall hr.le).trans hrs)
