/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.Algebra.Module.Conic
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Velocities in closed conic sets

A constraint on short forward displacements passes to the velocity. In particular, if all
differences of points of an orbit belong to a closed conic set, so do its velocities.
-/

public section

open Filter Topology TauCeti

/-- If all sufficiently short forward displacements belong to a closed conic set, then
the derivative belongs to it too. No symmetry of the set is needed. -/
theorem HasDerivAt.mem_of_isConic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {v : E} {t : ℝ} {C : Set E} (hf : HasDerivAt f v t)
    (hC : IsClosed C) (hcone : IsConic ℝ C)
    (h : ∀ᶠ r in 𝓝[>] 0, f (t + r) - f t ∈ C) : v ∈ C := by
  refine hC.mem_of_tendsto hf.tendsto_slope_zero_right ?_
  filter_upwards [h, self_mem_nhdsWithin] with r hr hrpos
  exact hcone.smul_mem (inv_pos.mpr hrpos) hr
