/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.Linarith

/-!
# Overhanging free surfaces

For a planar fluid region above the horizontal bed at height zero, test the horizontal
projection on the part of the frontier strictly above the bed. A vertical chord with both
ends outside the fluid and above the bed detects an overhang. The example below constructs
such a chord in a disc joined to a strip by a narrow neck.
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

/-- A unit-depth strip joined to the disc of radius five centred at `(0, 7)` by a neck
of width two. The neck overlaps the interiors of both the strip and the disc. -/
def stripWithNeck : Set (ℝ × ℝ) :=
  {p | 0 < p.2 ∧ p.2 < 1} ∪ {p | p.1 ^ 2 + (p.2 - 7) ^ 2 < 25} ∪
    {p | -1 < p.1 ∧ p.1 < 1 ∧ 0 < p.2 ∧ p.2 < 7}

/-- The strip with a neck is the union of the strip, the disc and the neck. -/
theorem stripWithNeck_def :
    stripWithNeck =
      {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < 1} ∪ {p | p.1 ^ 2 + (p.2 - 7) ^ 2 < 25} ∪
        {p | -1 < p.1 ∧ p.1 < 1 ∧ 0 < p.2 ∧ p.2 < 7} :=
  (rfl)

/-- A point lies in the strip with a neck exactly when it satisfies the inequalities of the
strip, of the disc or of the neck. -/
@[simp]
theorem mem_stripWithNeck_iff {p : ℝ × ℝ} :
    p ∈ stripWithNeck ↔
      (0 < p.2 ∧ p.2 < 1) ∨ p.1 ^ 2 + (p.2 - 7) ^ 2 < 25 ∨
        (-1 < p.1 ∧ p.1 < 1 ∧ 0 < p.2 ∧ p.2 < 7) := by
  simp only [stripWithNeck_def, mem_union, mem_ofPred_eq, or_assoc]

/-- The vertical line at abscissa three misses the neck and cuts the disc at heights
three and eleven, giving two distinct points on the free surface. -/
theorem not_injOn_fst_frontier_stripWithNeck :
    ¬ InjOn Prod.fst (frontier stripWithNeck ∩ {p | 0 < p.2}) := by
  apply not_injOn_fst_frontier_of_vertical_chord (x := 3) (a := 3) (b := 11)
  · norm_num
  · norm_num
  · intro y hy
    refine mem_stripWithNeck_iff.mpr (.inr (.inl ?_))
    simp only
    nlinarith [mul_pos (sub_pos.mpr hy.1) (sub_pos.mpr hy.2)]
  · norm_num
  · norm_num

end TauCeti
