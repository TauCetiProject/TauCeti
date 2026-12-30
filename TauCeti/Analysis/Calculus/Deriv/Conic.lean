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
the right derivative belongs to it too. No symmetry of the set is needed. -/
theorem HasDerivWithinAt.mem_of_isConic {𝕜 : Type*} [NontriviallyNormedField 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [OrderTopology 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {f : 𝕜 → E} {v : E} {t : 𝕜} {C : Set E} (hf : HasDerivWithinAt f v (Set.Ioi t) t)
    (hC : IsClosed C) (hcone : IsConic 𝕜 C)
    (h : ∀ᶠ u in 𝓝[>] t, f u - f t ∈ C) : v ∈ C := by
  refine hC.mem_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t)).mp hf) ?_
  filter_upwards [h, self_mem_nhdsWithin] with u hu htu
  rw [slope_def_module]
  exact hcone.smul_mem (inv_pos.mpr (sub_pos.mpr htu)) hu
