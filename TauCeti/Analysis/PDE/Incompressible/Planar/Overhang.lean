/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Ring.Real

/-!
# Overhanging free surfaces

A vertical chord can show that horizontal projection fails to be injective on the part of
a planar set's frontier above the bed at height zero. When this part of the frontier is
the free surface, the surface is overhanging, meaning it cannot be written as a graph
over the horizontal coordinate.
-/

public section

open Set

namespace TauCeti

/-- Suppose an open vertical segment of positive length lies in `Ω` and both endpoints
lie outside `Ω` at positive heights. Then horizontal projection is not injective on the
part of the frontier of `Ω` above the bed at height zero. -/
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
