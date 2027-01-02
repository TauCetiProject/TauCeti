/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.Planar.Overhang
import Mathlib.Tactic.Linarith

/-!
# An overhanging free surface

A narrow neck joins a unit strip to a disc. The vertical chord at horizontal coordinate
three misses the neck and meets the free surface at two different heights.
-/

public section

open Set

namespace TauCeti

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

/-- The horizontal projection fails to be injective on the part of the frontier of
`stripWithNeck` above the bed. Thus the free surface is overhanging. -/
theorem not_injOn_fst_frontier_stripWithNeck :
    ¬ InjOn Prod.fst (frontier stripWithNeck ∩ {p | 0 < p.2}) := by
  -- At x = 3 the line misses the neck, and the disc inequality reduces to (y - 7)² < 16.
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
