/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Int.Basic
public import Mathlib.Order.Interval.Set.Basic
import Mathlib.Order.SuccPred.Archimedean
import Mathlib.Order.SuccPred.Int

/-!
# North-east lattice paths

A `TauCeti.LatticePath` indexes vertices by the sum of their coordinates.
The north and east unit steps imply `TauCeti.LatticePath.vertex_monotone`
for the coordinatewise order on vertices.
-/

public section

namespace TauCeti

/-- A north-east lattice path with first level `a` and last level `b`. The level of a vertex
is the sum of its coordinates. At consecutive levels the horizontal coordinate increases by zero
or one, so the step is a north or east unit step, respectively. -/
@[ext] structure LatticePath (a b : ℤ) where
  le : a ≤ b
  /-- The vertex of the path at the given level. -/
  vertex : Set.Icc a b → ℤ × ℤ
  level (i : Set.Icc a b) : (vertex i).1 + (vertex i).2 = i
  step (i j : Set.Icc a b) (h : (j : ℤ) = i + 1) :
    (vertex i).1 ≤ (vertex j).1 ∧ (vertex j).1 ≤ (vertex i).1 + 1

namespace LatticePath

variable {a b : ℤ}

/-- The vertex of `p` on its first level. -/
def start (p : LatticePath a b) : ℤ × ℤ :=
  p.vertex ⟨a, le_rfl, p.le⟩

/-- Evaluating a path at its first level gives its start. -/
@[simp] theorem vertex_left (p : LatticePath a b) (h : a ∈ Set.Icc a b) :
    p.vertex ⟨a, h⟩ = p.start := by rfl

/-- The sum of the coordinates of `p.start` is the first level `a`. -/
@[simp] theorem start_level (p : LatticePath a b) : p.start.1 + p.start.2 = a :=
  p.level _

/-- The vertex of `p` on its last level. -/
def finish (p : LatticePath a b) : ℤ × ℤ :=
  p.vertex ⟨b, p.le, le_rfl⟩

/-- Evaluating a path at its last level gives its finish. -/
@[simp] theorem vertex_right (p : LatticePath a b) (h : b ∈ Set.Icc a b) :
    p.vertex ⟨b, h⟩ = p.finish := by rfl

/-- The sum of the coordinates of `p.finish` is the last level `b`. -/
@[simp] theorem finish_level (p : LatticePath a b) : p.finish.1 + p.finish.2 = b :=
  p.level _

/-- Both coordinates of a north-east lattice path are nondecreasing. -/
theorem vertex_monotone (p : LatticePath a b) : Monotone p.vertex :=
  monotone_of_le_succ fun i hi ↦ by
    have hmem : Order.succ (i : ℤ) ∈ Set.Icc a b :=
      Classical.byContradiction fun h ↦ hi (isMax_of_succ_notMem h)
    have hj : (Order.succ i : Set.Icc a b).val = (i : ℤ) + 1 :=
      (coe_succ_of_mem hmem).trans (Order.succ_eq_add_one _)
    have ⟨hx, hx₁⟩ := p.step i (Order.succ i) hj
    have h₁ := p.level i
    have h₂ := p.level (Order.succ i)
    exact Prod.le_def.mpr ⟨hx, by omega⟩

/-- The start vertex is below every vertex of the path. -/
theorem start_le_vertex (p : LatticePath a b) (i : Set.Icc a b) : p.start ≤ p.vertex i := by
  have hi : (⟨a, le_rfl, p.le⟩ : Set.Icc a b) ≤ i := i.property.1
  simpa only [vertex_left] using p.vertex_monotone hi

/-- Every vertex of the path is below its finish vertex. -/
theorem vertex_le_finish (p : LatticePath a b) (i : Set.Icc a b) : p.vertex i ≤ p.finish := by
  have hi : i ≤ (⟨b, p.le, le_rfl⟩ : Set.Icc a b) := i.property.2
  simpa only [vertex_right] using p.vertex_monotone hi

/-- The start of a north-east lattice path is below its finish in both coordinates. -/
theorem start_le_finish (p : LatticePath a b) : p.start ≤ p.finish := by
  simpa only [vertex_right] using p.start_le_vertex ⟨b, p.le, le_rfl⟩

end LatticePath
end TauCeti
