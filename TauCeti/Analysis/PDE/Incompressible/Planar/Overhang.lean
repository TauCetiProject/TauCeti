/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Ring.Real

/-!
# Overhanging free surfaces

For a planar fluid region above the horizontal bed at height zero, test the horizontal
projection on the part of the frontier strictly above the bed. A vertical chord with both
ends outside the fluid and above the bed detects an overhang.
-/

public section

open Set

namespace TauCeti

/-- If a vertical open segment lies in the fluid and both endpoints lie outside it above
the bed, the free surface is overhanging. No regularity of the region is required. -/
theorem not_injOn_fst_frontier_of_vertical_chord {Ω : Set (ℝ × ℝ)} {x a b : ℝ}
    (ha : 0 < a) (hab : a < b) (hseg : MapsTo (Prod.mk x) (Ioo a b) Ω)
    (hlo : (x, a) ∉ Ω) (hhi : (x, b) ∉ Ω) :
    ¬ InjOn Prod.fst (frontier Ω ∩ {p | 0 < p.2}) := by
  have hc := hseg.closure (continuous_const.prodMk continuous_id)
  rw [closure_Ioo hab.ne] at hc
  have hl : (x, a) ∈ frontier Ω :=
    ⟨hc (left_mem_Icc.mpr hab.le), fun h => hlo (interior_subset h)⟩
  have hr : (x, b) ∈ frontier Ω :=
    ⟨hc (right_mem_Icc.mpr hab.le), fun h => hhi (interior_subset h)⟩
  intro hinj
  exact hab.ne (congrArg Prod.snd (hinj ⟨hl, ha⟩ ⟨hr, ha.trans hab⟩ rfl))

end TauCeti
