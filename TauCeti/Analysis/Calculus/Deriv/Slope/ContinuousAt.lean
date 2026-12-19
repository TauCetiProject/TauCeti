/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Uniform
public import Mathlib.LinearAlgebra.AffineSpace.Slope
public import Mathlib.Topology.Algebra.Module.Basic

/-!
# Convergent difference quotients give continuity

A curve `c : 𝕜 → X` in a topological vector space whose difference quotients
`(c s - c t) / (s - t)` converge as `s → t` is continuous at `t`
(`TauCeti.continuousAt_of_tendsto_slope`), since `c s - c t = (s - t) • (c s - c t) / (s - t)` and
`s - t → 0`. In a normed space this is `HasDerivAt.continuousAt`; the statement here needs no
norm on `X`, and applies for instance to curves in spaces of smooth functions or sections with the
topology of compact convergence of all derivatives.
-/

public section

open Filter Topology

namespace TauCeti

variable {𝕜 X : Type*} [NormedField 𝕜] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [ContinuousSMul 𝕜 X]

/-- A curve in a topological vector space whose difference quotients at `t` converge is
continuous at `t`. -/
theorem continuousAt_of_tendsto_slope {c : 𝕜 → X} {c' : X} {t : 𝕜}
    (h : Tendsto (slope c t) (𝓝[≠] t) (𝓝 c')) : ContinuousAt c t := by
  rw [← continuousWithinAt_compl_self, ContinuousWithinAt]
  have hsub : Tendsto (fun s : 𝕜 ↦ s - t) (𝓝[≠] t) (𝓝 (t - t)) :=
    tendsto_nhdsWithin_of_tendsto_nhds ((continuous_id.sub continuous_const).tendsto t)
  have h' := (tendsto_const_nhds (x := c t)).add (hsub.smul h)
  simp only [sub_self, zero_smul, add_zero, sub_smul_slope, vsub_eq_sub, add_sub_cancel] at h'
  exact h'

end TauCeti
