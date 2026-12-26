/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.Cell
public import TauCeti.NumericalAnalysis.FiniteElement.Mesh
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Set.Card.Arithmetic
import TauCeti.Analysis.MeanInequalities
import TauCeti.Analysis.Convex.BoundedOverlap
import TauCeti.Analysis.Convex.Combination
import TauCeti.Combinatorics.SimpleGraph.Walk.Growth

/-!
# Local consequences of shape regularity

Let `M` be a simplicial mesh of dimension `d ≥ 1` whose cells satisfy `h_K ≤ σ ρ_K`, where `h_K`
is the diameter of the cell `K` and `ρ_K` the diameter of its inscribed ball. This file proves
the two local finiteness properties of such a mesh that turn estimates on single cells and on
patches of cells into global estimates.

* **Bounded overlap** (`TauCeti.SimplicialMesh.ncard_cells_meeting_le`): every point lies in at
  most `⌊(1 + 2σ) ^ d⌋₊` closed cells. The bound depends only on `d` and `σ`, not on the mesh.
  Since two cells that meet share a vertex, every cell meets at most `N = (d + 1) ⌊(1 + 2σ) ^ d⌋₊`
  closed cells (`TauCeti.SimplicialMesh.ncard_cells_inter_nonempty_le`). Hence bounds
  `a_K ≤ ∑_{K' ∩ K ≠ ∅} b_K'` on the patches of cells sum to `∑_K a_K ^ p ≤ N ^ p ∑_K b_K ^ p`
  for `p ≥ 1` (`TauCeti.SimplicialMesh.sum_rpow_le_of_le_sum_inter_nonempty`).
* **Neighbouring cells** (`TauCeti.SimplicialMesh.cellDiam_le_pow_mul_cellDiam_of_inter_nonempty`):
  if `d ≥ 2` and the mesh has connected stars, any two cells that meet have comparable diameters,
  `h_K ≤ σ ^ (⌊(1 + 2σ) ^ d⌋₊ - 1) h_{K'}`. Two cells sharing a facet share an edge when
  `d ≥ 2`, and every edge of `K` is at least `ρ_K` long, so `h_K ≤ σ h_{K'}`
  (`TauCeti.SimplicialMesh.SharesFacet.cellDiam_le_mul_cellDiam`); a path of cells through a
  common point visits each cell of its star at most once, which bounds its length by the overlap.
  The constant `κ ≥ 1` of the comparison `h_K ≤ κ h_{K'}` can be chosen before the mesh
  (`TauCeti.SimplicialMesh.exists_cellDiam_le_mul_cellDiam_of_inter_nonempty`).

In dimension one the comparison of neighbouring cells fails: every mesh of intervals satisfies
`h_K = ρ_K`, while the adjacent cells `[0, 1]` and `[1, 1 + ε]` have diameters in ratio `1 / ε`.
Without connected stars it fails in dimension two as well: two equilateral triangles of
diameters `1` and `ε` meeting only at a common vertex form a mesh with `h_K ≤ √3 ρ_K`.

## References

* A. Ern and J.-L. Guermond, *Finite Elements I: Approximation and Interpolation*, Springer,
  2021, Remark 11.5 (bounded number of cells containing a point) and Proposition 11.6
  (neighbouring cells of a shape-regular mesh have comparable diameters).
-/

public section

open Affine Metric Set

namespace TauCeti.SimplicialMesh

variable {d : ℕ} [NeZero d] (M : SimplicialMesh d) {σ : ℝ}

/-- **Bounded overlap.** If every cell of a mesh of dimension `d ≥ 1` satisfies `h_K ≤ σ ρ_K`,
then every point lies in at most `⌊(1 + 2σ) ^ d⌋₊` closed cells. -/
theorem ncard_cells_meeting_le (hσ : ∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball)
    (x : EuclideanSpace ℝ (Fin d)) :
    {i | x ∈ (M.cell i).closedInterior}.ncard ≤ ⌊(1 + 2 * σ) ^ d⌋₊ := by
  classical
  rcases eq_empty_or_nonempty {i | x ∈ (M.cell i).closedInterior} with hS | ⟨i₀, -⟩
  · simp [hS]
  have hσ₀ : 0 ≤ σ := zero_le_one.trans ((M.cell i₀).one_le_of_cellDiam_le_mul_cellInball (hσ i₀))
  -- Each closed cell containing `x` is star-convex about `x` and contains its inscribed ball,
  -- whose centre is at most `h_K ≤ 2σ r_K` from `x`; the open cells are pairwise disjoint.
  have h := card_le_of_starConvex_of_pairwiseDisjoint_interior
    (s := {i | x ∈ (M.cell i).closedInterior}.toFinset) (K := fun i ↦ (M.cell i).closedInterior)
    (c := fun i ↦ (M.cell i).incenter) (r := fun i ↦ (M.cell i).inradius) (R := 2 * σ)
    (by positivity)
    (fun i hi ↦ (M.cell i).convex_closedInterior.starConvex (by simpa using hi))
    (fun i _ ↦ (M.cell i).inradius_pos)
    (fun i _ ↦
      ((M.cell i).ball_incenter_inradius_subset_interior (M.affineSpan_cell_eq_top i)).trans
        (M.cell i).interior_subset_closedInterior)
    (fun i hi ↦ by
      have hc := (M.cell i).interior_subset_closedInterior (M.cell i).incenter_mem_interior
      have hdist := ((M.cell i).dist_le_cellDiam (by simpa using hi) hc).trans (hσ i)
      rwa [Simplex.cellInball_def, ← mul_assoc, mul_comm σ] at hdist)
    (fun i _ j _ hij ↦ M.disjoint_interior_closedInterior hij)
  rw [finrank_euclideanSpace_fin, ← ncard_eq_toFinset_card'] at h
  exact Nat.le_floor h

/-- **Bounded patches.** If every cell of a mesh of dimension `d ≥ 1` satisfies `h_K ≤ σ ρ_K`, then
every closed cell meets at most `(d + 1) ⌊(1 + 2σ) ^ d⌋₊` closed cells, itself included: two cells
that meet share a vertex, and each vertex lies in at most `⌊(1 + 2σ) ^ d⌋₊` cells. -/
theorem ncard_cells_inter_nonempty_le (hσ : ∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball)
    (i : Fin M.numCells) :
    {j | ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty}.ncard ≤
      (d + 1) * ⌊(1 + 2 * σ) ^ d⌋₊ := by
  -- A cell meeting the cell `i` contains one of its vertices.
  have hsub : {j | ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty} ⊆
      ⋃ a, {j | (M.cell i).points a ∈ (M.cell j).closedInterior} := by
    intro j hj
    rw [mem_ofPred_eq, M.conforming, convexHull_nonempty_iff] at hj
    obtain ⟨-, ⟨a, rfl⟩, b, hb⟩ := hj
    exact mem_iUnion.2 ⟨a, hb ▸ (M.cell j).point_mem_closedInterior b⟩
  calc _ ≤ (⋃ a, {j | (M.cell i).points a ∈ (M.cell j).closedInterior}).ncard :=
        ncard_le_ncard hsub (toFinite _)
    _ ≤ ∑ a, {j | (M.cell i).points a ∈ (M.cell j).closedInterior}.ncard :=
        ncard_iUnion_le_of_fintype _
    _ ≤ ∑ _a : Fin (d + 1), ⌊(1 + 2 * σ) ^ d⌋₊ :=
        Finset.sum_le_sum fun a _ ↦ M.ncard_cells_meeting_le hσ _
    _ = (d + 1) * ⌊(1 + 2 * σ) ^ d⌋₊ := by simp

open scoped Classical in
/-- **Patch bounds sum to global bounds.** Let every cell of a mesh of dimension `d ≥ 1` satisfy
`h_K ≤ σ ρ_K`, and let nonnegative numbers `a_K` and `b_K` attached to the cells satisfy
`a_K ≤ ∑_{K' ∩ K ≠ ∅} b_K'`, a sum over the patch of cells meeting `K`. Then for `p ≥ 1`,
`∑_K a_K ^ p ≤ N ^ p ∑_K b_K ^ p`, where `N = (d + 1) ⌊(1 + 2σ) ^ d⌋₊` bounds the number of cells
of a patch. -/
theorem sum_rpow_le_of_le_sum_inter_nonempty
    (hσ : ∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) {a b : Fin M.numCells → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (hab : ∀ i, a i ≤
      ∑ j with ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty, b j)
    {p : ℝ} (hp : 1 ≤ p) :
    ∑ i, a i ^ p ≤ (((d + 1) * ⌊(1 + 2 * σ) ^ d⌋₊ : ℕ) : ℝ) ^ p * ∑ j, b j ^ p := by
  set S : Fin M.numCells → Finset (Fin M.numCells) := fun i ↦
    Finset.univ.filter fun j ↦ ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty
  have hS (i : Fin M.numCells) : (S i).card ≤ (d + 1) * ⌊(1 + 2 * σ) ^ d⌋₊ := by
    have h := M.ncard_cells_inter_nonempty_le hσ i
    rwa [ncard_eq_toFinset_card', toFinset_ofPred] at h
  -- Meeting is symmetric, so every cell lies in at most as many patches as a patch has cells.
  refine Real.sum_rpow_le_rpow_mul_sum_rpow_of_le_sum S hS (fun j ↦ ?_) ha hb hab hp
  refine le_of_eq_of_le (congrArg Finset.card (Finset.filter_congr fun i _ ↦ ?_)) (hS j)
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, inter_comm]

/-- In a mesh of dimension `d ≥ 2`, if the cell `i` satisfies `h_K ≤ σ ρ_K` and shares a facet with
the cell `j`, then `h_{K_i} ≤ σ h_{K_j}`. -/
theorem SharesFacet.cellDiam_le_mul_cellDiam {M : SimplicialMesh d} {i j : Fin M.numCells}
    (h : M.SharesFacet i j) (hd : 2 ≤ d)
    (hσ : (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) :
    (M.cell i).cellDiam ≤ σ * (M.cell j).cellDiam := by
  classical
  -- A common facet has `d ≥ 2` vertices, so the cells share two distinct vertices.
  have hcard : 1 < (M.cellVertices i ∩ M.cellVertices j).card := by
    rw [(M.sharesFacet_iff_card_inter i j).1 h]
    omega
  obtain ⟨p, q, hp, hq, hpq⟩ := Finset.one_lt_card_iff.1 hcard
  simp only [Finset.mem_inter, mem_cellVertices] at hp hq
  obtain ⟨⟨a, rfl⟩, b, hb⟩ := hp
  obtain ⟨⟨a', rfl⟩, b', hb'⟩ := hq
  exact (M.cell i).cellDiam_le_mul_cellDiam hσ (fun haa' ↦ hpq (congrArg _ haa'))
    (hb ▸ (M.cell j).point_mem_closedInterior b) (hb' ▸ (M.cell j).point_mem_closedInterior b')

/-- **Neighbouring cells.** In a mesh of dimension `d ≥ 2` with connected stars whose cells
satisfy `h_K ≤ σ ρ_K`, two cells that meet have comparable diameters:
`h_{K_i} ≤ σ ^ (⌊(1 + 2σ) ^ d⌋₊ - 1) h_{K_j}`. -/
theorem cellDiam_le_pow_mul_cellDiam_of_inter_nonempty (hd : 2 ≤ d)
    (hσ : ∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) (hM : M.HasConnectedStars)
    {i j : Fin M.numCells}
    (hij : ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty) :
    (M.cell i).cellDiam ≤ σ ^ (⌊(1 + 2 * σ) ^ d⌋₊ - 1) * (M.cell j).cellDiam := by
  obtain ⟨x, hi, hj⟩ := hij
  have hσ₁ := (M.cell i).one_le_of_cellDiam_le_mul_cellInball (hσ i)
  -- The cells containing `x`, joined when they share a facet.
  let G : SimpleGraph {a | x ∈ (M.cell a).closedInterior} :=
    SimpleGraph.fromRel fun a b ↦ M.SharesFacet a b
  have hreach (b : Fin M.numCells) (hib : Relation.ReflTransGen (fun a b ↦ M.SharesFacet a b ∧
      x ∈ (M.cell a).closedInterior ∧ x ∈ (M.cell b).closedInterior) i b)
      (hb : x ∈ (M.cell b).closedInterior) : G.Reachable ⟨i, hi⟩ ⟨b, hb⟩ := by
    induction hib with
    | refl => rfl
    | tail _ hbc ih =>
      exact (ih hbc.2.1).trans (SimpleGraph.Adj.reachable
        ((SimpleGraph.fromRel_adj _ _ _).2 ⟨fun h ↦ hbc.1.ne (congrArg Subtype.val h), .inl hbc.1⟩))
  -- A path through the star of `x` has fewer edges than the star has cells.
  obtain ⟨p, hp⟩ := (hreach j (M.hasConnectedStars_iff.1 hM x i j hi hj) hj).exists_isPath
  have hlen : p.length ≤ ⌊(1 + 2 * σ) ^ d⌋₊ - 1 := by
    have h₁ := hp.length_lt_natCard
    have h₂ := M.ncard_cells_meeting_le hσ x
    rw [Nat.card_coe_set_eq] at h₁
    omega
  -- Each edge of the path multiplies the diameter by at most `σ`.
  have hstep := SimpleGraph.Walk.apply_le_pow_length_mul (G := G)
    (f := fun a ↦ (M.cell a.val).cellDiam) (by linarith) (fun a b hab ↦ by
      obtain ⟨-, h | h⟩ := (SimpleGraph.fromRel_adj _ _ _).1 hab
      exacts [h.cellDiam_le_mul_cellDiam hd (hσ a),
        h.symm.cellDiam_le_mul_cellDiam hd (hσ a)]) p
  exact hstep.trans (by gcongr; exact Simplex.cellDiam_nonneg _)

/-- **Neighbouring cells, uniformly.** In dimension `d ≥ 2`, for every `σ` there is `κ ≥ 1` such
that on every mesh with connected stars whose cells satisfy `h_K ≤ σ ρ_K`, two cells that meet have
`h_{K_i} ≤ κ h_{K_j}`. The constant `κ = max (σ ^ (⌊(1 + 2σ) ^ d⌋₊ - 1)) 1` of
`TauCeti.SimplicialMesh.cellDiam_le_pow_mul_cellDiam_of_inter_nonempty` is chosen before the mesh,
and `1 ≤ κ` lets its powers bound all lower powers. -/
theorem exists_cellDiam_le_mul_cellDiam_of_inter_nonempty (hd : 2 ≤ d) (σ : ℝ) :
    ∃ κ : ℝ, 1 ≤ κ ∧ ∀ M : SimplicialMesh d,
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) → M.HasConnectedStars →
      ∀ {i j : Fin M.numCells}, ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty →
        (M.cell i).cellDiam ≤ κ * (M.cell j).cellDiam :=
  ⟨max (σ ^ (⌊(1 + 2 * σ) ^ d⌋₊ - 1)) 1, le_max_right _ _, fun M hσ hM _ j hij ↦
    (M.cellDiam_le_pow_mul_cellDiam_of_inter_nonempty hd hσ hM hij).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (M.cell j).cellDiam_nonneg)⟩

end TauCeti.SimplicialMesh
