/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.TopologicalCombinatorics.Cells
import Mathlib.Algebra.BigOperators.Fin

/-!
# Labellings of the Kuhn subdivision

`IsSpernerLabelling` expresses the boundary condition on the simplex grid. It is preserved
by restriction to the last coordinate hyperplane. For any labelling, `fullyLabelledCells`
collects the cells whose labels in staircase order form a permutation.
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

/-- On the last coordinate hyperplane, dropping the last coordinate gives a Sperner labelling
in one lower dimension. -/
theorem IsSpernerLabelling.exists_restriction {L : (Fin (n + 2) → ℤ) → Fin (n + 2)}
    (h : IsSpernerLabelling (n + 1) N L) :
    ∃ lab, IsSpernerLabelling n N lab ∧
      ∀ x ∈ simplexGrid n N, L (Fin.snoc x 0) = (lab x).castSucc := by
  have hne (x) (hx : x ∈ simplexGrid n N) :
      (Fin.snoc x 0 : Fin (n + 2) → ℤ) (L (Fin.snoc x 0)) ≠ 0 := by
    apply isSpernerLabelling_iff.1 h
    obtain ⟨hx, hsum⟩ := mem_simplexGrid.1 hx
    refine mem_simplexGrid.2 ⟨fun i ↦ ?_, ?_⟩
    · exact Fin.lastCases (by simp) (fun j ↦ by simpa using hx j) i
    · simpa [Fin.sum_univ_castSucc] using hsum
  have hcast (x) (hx : x ∈ simplexGrid n N) : ∃ i : Fin (n + 1), i.castSucc = L (Fin.snoc x 0) := by
    apply Fin.eq_castSucc_of_ne_last
    intro he
    exact hne x hx (by simp [he])
  choose! lab hlab using hcast
  refine ⟨lab, isSpernerLabelling_iff.2 fun x hx ↦ ?_, fun x hx ↦ (hlab x hx).symm⟩
  simpa only [← hlab x hx, Fin.snoc_castSucc] using hne x hx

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

/-- Equivalently, the image of the vertex set is the whole label set. -/
theorem mem_fullyLabelledCells_iff_image_eq_univ {lab : (Fin (n + 1) → ℤ) → Fin (n + 1)}
    {c : (Fin (n + 1) → ℤ) × Equiv.Perm (Fin n)} :
    c ∈ fullyLabelledCells n N lab ↔
      c ∈ kuhnCells n N ∧ (kuhnCellVertices c).image lab = univ := by
  rw [mem_fullyLabelledCells, Finite.injective_iff_surjective]
  simp [Finset.ext_iff, Function.Surjective]

end TauCeti.TopologicalCombinatorics
