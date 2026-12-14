/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.ShapeRegularity

/-!
# Cell patches and global sums of local estimates

The closed patch of a cell consists of all closed cells meeting it, including the cell
itself. Conformity ensures that two cells meet exactly when they share a vertex. Thus a
patch in a shape-regular mesh has at most `(d + 1) * ⌊(1 + 2σ) ^ d⌋₊` cells: sum the
existing point-incidence bound over the vertices of its central cell.

Symmetry of cell intersection gives the same bound on the number of patches in which a
cell occurs. Consequently sums of nonnegative integrals over patches are bounded by this
constant times the integral over the mesh region. This is the summation step that converts
patch-local interpolation estimates into global error estimates. Shared faces are discarded
only up to Lebesgue null sets; no connected-star or quasi-uniformity assumption is needed.

## References

* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*,
  3rd ed., Springer, 2008, §4.8, (4.8.9)–(4.8.16).
* A. Ern and J.-L. Guermond, *Finite Elements I: Approximation and Interpolation*,
  Springer, 2021, Remark 11.5.
-/

public section

open Set MeasureTheory
open scoped ENNReal

namespace TauCeti.SimplicialMesh

variable {d : ℕ} (M : SimplicialMesh d)

/-- The indices of the cells meeting the closed cell `i`, including `i` itself. -/
noncomputable def patchCells (i : Fin M.numCells) : Finset (Fin M.numCells) := by
  classical
  exact Finset.univ.filter fun j =>
    ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty

@[simp]
theorem mem_patchCells {i j : Fin M.numCells} :
    j ∈ M.patchCells i ↔
      ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty := by
  classical
  simp [patchCells]

/-- Incidence of a cell in another cell's patch is symmetric. -/
theorem mem_patchCells_comm {i j : Fin M.numCells} :
    j ∈ M.patchCells i ↔ i ∈ M.patchCells j := by
  simp only [mem_patchCells, inter_comm]

/-- Every cell belongs to its own patch. -/
theorem self_mem_patchCells (i : Fin M.numCells) : i ∈ M.patchCells i := by
  simp only [mem_patchCells, inter_self]
  exact ⟨(M.cell i).points 0, (M.cell i).point_mem_closedInterior 0⟩

/-- Two cells of a conforming mesh meet if and only if they share a vertex. -/
theorem mem_patchCells_iff_exists_common_vertex {i j : Fin M.numCells} :
    j ∈ M.patchCells i ↔ ∃ x ∈ M.cellVertices i, x ∈ M.cellVertices j := by
  rw [mem_patchCells, M.conforming, convexHull_nonempty_iff]
  simp only [Set.Nonempty, mem_inter_iff, mem_cellVertices]

/-- The closed patch of cell `i` is the union of all closed cells meeting it. -/
noncomputable def cellPatch (i : Fin M.numCells) : Set (EuclideanSpace ℝ (Fin d)) :=
  ⋃ j ∈ M.patchCells i, (M.cell j).closedInterior

@[simp]
theorem mem_cellPatch {i : Fin M.numCells} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ M.cellPatch i ↔ ∃ j ∈ M.patchCells i, x ∈ (M.cell j).closedInterior := by
  simp [cellPatch]

/-- Each closed cell is contained in its patch. -/
theorem closedInterior_subset_cellPatch (i : Fin M.numCells) :
    (M.cell i).closedInterior ⊆ M.cellPatch i :=
  fun _ hx => M.mem_cellPatch.mpr ⟨i, M.self_mem_patchCells i, hx⟩

/-- Cell patches lie in the mesh region. -/
theorem cellPatch_subset_domain (i : Fin M.numCells) : M.cellPatch i ⊆ M.domain := by
  rintro x hx
  obtain ⟨j, -, hj⟩ := M.mem_cellPatch.mp hx
  exact M.closedInterior_subset_domain j hj

/-- A closed cell patch is compact. -/
theorem isCompact_cellPatch (i : Fin M.numCells) : IsCompact (M.cellPatch i) := by
  exact (M.patchCells i).isCompact_biUnion fun j _ => (M.cell j).isCompact_closedInterior

/-- Double counting patch membership counts each cell with the cardinality of its own patch.
The coefficient type may in particular be real or extended nonnegative real. -/
theorem sum_patchCells_eq {A : Type*} [AddCommMonoid A] (a : Fin M.numCells → A) :
    ∑ i, ∑ j ∈ M.patchCells i, a j = ∑ j, (M.patchCells j).card • a j := by
  classical
  calc
    _ = ∑ i, ∑ j, if j ∈ M.patchCells i then a j else 0 := by
      congr 1
      funext i
      rw [← Finset.sum_filter]
      simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
    _ = ∑ j, ∑ i, if i ∈ M.patchCells j then a j else 0 := by
      rw [Finset.sum_comm]
      congr 1
      funext j
      congr 1
      funext i
      simp only [M.mem_patchCells_comm (i := i) (j := j)]
    _ = _ := by
      congr 1
      funext j
      rw [← Finset.sum_filter]
      simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const]

variable [NeZero d] {σ : ℝ}

/-- A cell patch contains at most `(d + 1) * ⌊(1 + 2σ) ^ d⌋₊` cells on a shape-regular mesh.
Conformity reduces the count to the stars of its `d + 1` vertices. -/
theorem card_patchCells_le
    (hσ : ∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) (i : Fin M.numCells) :
    (M.patchCells i).card ≤ (d + 1) * ⌊(1 + 2 * σ) ^ d⌋₊ := by
  classical
  have hsub : M.patchCells i ⊆ (M.cellVertices i).biUnion
      (fun x => Finset.univ.filter fun j => x ∈ (M.cell j).closedInterior) := by
    intro j hj
    obtain ⟨x, hx, hxj⟩ := M.mem_patchCells_iff_exists_common_vertex.mp hj
    obtain ⟨v, rfl⟩ := M.mem_cellVertices.mp hxj
    exact Finset.mem_biUnion.mpr
      ⟨(M.cell j).points v, hx, by simp [(M.cell j).point_mem_closedInterior]⟩
  refine (Finset.card_le_card hsub).trans ?_
  rw [← M.card_cellVertices i]
  apply Finset.card_biUnion_le_card_mul
  intro x _
  simpa only [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred] using
    M.ncard_cells_meeting_le hσ x

/-- Uniform summation bound for nonnegative cell quantities over all cell patches. -/
theorem sum_patchCells_le
    (hσ : ∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball)
    (a : Fin M.numCells → ℝ≥0∞) :
    ∑ i, ∑ j ∈ M.patchCells i, a j ≤
      ((d + 1) * ⌊(1 + 2 * σ) ^ d⌋₊) • ∑ j, a j := by
  rw [M.sum_patchCells_eq, Finset.smul_sum]
  exact Finset.sum_le_sum fun j _ => nsmul_le_nsmul_left (a := a j) (by positivity)
    (M.card_patchCells_le hσ j)

/-- Integrals over a closed patch split into the integrals over its cells. -/
theorem lintegral_cellPatch_eq_sum (i : Fin M.numCells)
    (f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) :
    ∫⁻ x in M.cellPatch i, f x =
      ∑ j ∈ M.patchCells i, ∫⁻ x in (M.cell j).closedInterior, f x := by
  classical
  exact lintegral_biUnion_finset₀
    (fun _ _ _ _ hij => M.pairwise_aedisjoint_closedInterior hij)
    (fun j _ => (M.cell j).isClosed_closedInterior.measurableSet.nullMeasurableSet) f

/-- **Bounded overlap of cell patches for integration.** Summing the integral of a nonnegative
function over all closed cell patches costs at most the uniform patch cardinality. This applies
also to nonintegrable functions, without any measurability assumption on the integrand. -/
theorem sum_lintegral_cellPatch_le
    (hσ : ∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball)
    (f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) :
    ∑ i, ∫⁻ x in M.cellPatch i, f x ≤
      ((d + 1) * ⌊(1 + 2 * σ) ^ d⌋₊) • ∫⁻ x in M.domain, f x := by
  simp only [M.lintegral_cellPatch_eq_sum, M.lintegral_domain_eq_sum]
  exact M.sum_patchCells_le hσ _

end TauCeti.SimplicialMesh
