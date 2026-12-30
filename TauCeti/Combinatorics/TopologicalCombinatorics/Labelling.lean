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
`fullyLabelledCells` collects the cells whose labels in staircase order form a permutation. There
are none when the labelling misses a label (`fullyLabelledCells_eq_empty_of_forall_ne`).
-/

public section

open Finset

namespace TauCeti.TopologicalCombinatorics

variable {n N : ℕ}

/-- A labelling `lab` of the grid `simplexGrid n N` by `Fin (n + 1)` is a *Sperner labelling* when
every grid point `x` gets a label `i` with `x i ≠ 0`: no point of the facet `xᵢ = 0` of the
simplex is labelled `i`. Only the values of `lab` on the grid matter. -/
def IsSpernerLabelling (n N : ℕ) (lab : (Fin (n + 1) → ℤ) → Fin (n + 1)) : Prop :=
  ∀ x ∈ simplexGrid n N, x (lab x) ≠ 0

/-- Unfolds `IsSpernerLabelling`. -/
theorem isSpernerLabelling_iff {lab : (Fin (n + 1) → ℤ) → Fin (n + 1)} :
    IsSpernerLabelling n N lab ↔ ∀ x ∈ simplexGrid n N, x (lab x) ≠ 0 :=
  Iff.rfl

/-- The cells of the staircase subdivision `kuhnCells n N` that are *fully labelled* by `lab`:
their `n + 1` vertices carry `n + 1` different labels. -/
def fullyLabelledCells (n N : ℕ) (lab : (Fin (n + 1) → ℤ) → Fin (n + 1)) :
    Finset ((Fin (n + 1) → ℤ) × Equiv.Perm (Fin n)) :=
  (kuhnCells n N).filter fun c => Function.Injective fun t => lab (kuhnVertex c.1 c.2 t)

/-- A cell is fully labelled when the labels of its vertices are pairwise distinct. -/
@[simp] theorem mem_fullyLabelledCells {lab : (Fin (n + 1) → ℤ) → Fin (n + 1)}
    {c : (Fin (n + 1) → ℤ) × Equiv.Perm (Fin n)} :
    c ∈ fullyLabelledCells n N lab ↔
      c ∈ kuhnCells n N ∧ Function.Injective fun t => lab (kuhnVertex c.1 c.2 t) :=
  mem_filter

/-- A labelling of the grid that misses a label has no fully labelled cell. -/
theorem fullyLabelledCells_eq_empty_of_forall_ne {lab : (Fin (n + 1) → ℤ) → Fin (n + 1)}
    {i : Fin (n + 1)} (h : ∀ x ∈ simplexGrid n N, lab x ≠ i) : fullyLabelledCells n N lab = ∅ := by
  refine eq_empty_of_forall_notMem fun c hc => ?_
  obtain ⟨hcell, hinj⟩ := mem_fullyLabelledCells.1 hc
  obtain ⟨t, ht⟩ := Finite.surjective_of_injective hinj i
  exact h _ (mem_kuhnCells_iff_forall_mem.1 hcell t) ht

end TauCeti.TopologicalCombinatorics
