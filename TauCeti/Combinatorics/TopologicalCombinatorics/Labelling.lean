/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.TopologicalCombinatorics.Cells

/-!
# Labellings of the Kuhn subdivision

`IsSpernerLabelling` expresses the boundary condition on the simplex grid. For any labelling,
`fullyLabelledCells` collects the cells whose labels in staircase order form a permutation.
-/

public section

open Finset

namespace TauCeti.TopologicalCombinatorics

variable {n N : ℕ} {lab : (Fin (n + 1) → ℤ) → Fin (n + 1)}
  {c : (Fin (n + 1) → ℤ) × Equiv.Perm (Fin n)}

/-- A Sperner labelling chooses a nonzero coordinate at each grid point. -/
def IsSpernerLabelling (n N : ℕ) (lab : (Fin (n + 1) → ℤ) → Fin (n + 1)) : Prop :=
  ∀ x ∈ simplexGrid n N, x (lab x) ≠ 0

/-- Only the values of the labelling on the grid are constrained. -/
theorem isSpernerLabelling_iff :
    IsSpernerLabelling n N lab ↔ ∀ x ∈ simplexGrid n N, x (lab x) ≠ 0 := Iff.rfl

/-- The Kuhn cells whose vertices carry all labels. -/
def fullyLabelledCells (n N : ℕ) (lab : (Fin (n + 1) → ℤ) → Fin (n + 1)) :
    Finset ((Fin (n + 1) → ℤ) × Equiv.Perm (Fin n)) :=
  (kuhnCells n N).filter fun c ↦ (kuhnCellVertices c).image lab = univ

/-- A fully labelled cell is a cell with the whole label set as its image. -/
@[simp] theorem mem_fullyLabelledCells : c ∈ fullyLabelledCells n N lab ↔
    c ∈ kuhnCells n N ∧ (kuhnCellVertices c).image lab = univ :=
  mem_filter

/-- Equivalently, the labels in staircase order form a permutation. -/
theorem mem_fullyLabelledCells_iff_bijective : c ∈ fullyLabelledCells n N lab ↔
    c ∈ kuhnCells n N ∧ Function.Bijective fun t ↦ lab (kuhnVertex c.1 c.2 t) := by
  rw [mem_fullyLabelledCells, Fintype.bijective_iff_surjective_and_card]
  simp [Finset.ext_iff, Function.Surjective]

end TauCeti.TopologicalCombinatorics
