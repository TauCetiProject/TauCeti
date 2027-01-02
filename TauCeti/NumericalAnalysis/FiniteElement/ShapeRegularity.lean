/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.Cell.Basic
public import TauCeti.NumericalAnalysis.FiniteElement.Mesh
public import TauCeti.NumericalAnalysis.FiniteElement.Neighbor
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Geometry.Euclidean.Volume.MeasureSimplex
import TauCeti.Analysis.Convex.BoundedOverlap
import TauCeti.Analysis.Convex.Combination
import TauCeti.Analysis.MeanInequalities.Pow
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Combinatorics.SimpleGraph.Walk.Growth
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.OpenPos
import TauCeti.NumericalAnalysis.FiniteElement.AffineScaling

/-!
# Local consequences of shape regularity

Let `M` be a simplicial mesh of dimension `d ≥ 1` whose cells satisfy `h_K ≤ σ ρ_K`, where `h_K`
is the diameter of the cell `K` and `ρ_K` the diameter of its inscribed ball. This file proves
the local finiteness properties of such a mesh that turn estimates on single cells and on
patches of cells into global estimates.

* **Bounded overlap** (`TauCeti.SimplicialMesh.ncard_cells_meeting_le`): every point lies in at
  most `⌊(1 + 2σ) ^ d⌋₊` closed cells. The bound depends only on `d` and `σ`, not on the mesh.
* **Bounded patches** (`TauCeti.SimplicialMesh.ncard_cells_inter_nonempty_le`): every closed cell
  meets at most `(d + 1) ⌊(1 + 2σ) ^ d⌋₊` closed cells. Hence bounds on each cell by a sum over the
  cells meeting it give a bound of the `ℓʳ` sums over the mesh
  (`TauCeti.SimplicialMesh.sum_rpow_le_of_le_sum_inter_nonempty`).
* **Neighbouring cells** (`TauCeti.SimplicialMesh.cellDiam_le_pow_mul_cellDiam_of_inter_nonempty`):
  if `d ≥ 2` and the mesh has connected stars, any two cells that meet have comparable diameters,
  `h_K ≤ σ ^ (⌊(1 + 2σ) ^ d⌋₊ - 1) h_{K'}`. Two cells sharing a facet share an edge when
  `d ≥ 2`, and every edge of `K` is at least `ρ_K` long, so `h_K ≤ σ h_{K'}`
  (`TauCeti.SimplicialMesh.SharesFacet.cellDiam_le_mul_cellDiam`); a path of cells through a
  common point visits each cell of its star at most once, which bounds its length by the overlap.
  For estimates whose constants are fixed before the mesh,
  `TauCeti.SimplicialMesh.exists_cellDiam_le_mul_cellDiam_of_inter_nonempty` states the comparison
  with one constant `κ ≥ 1` depending only on `d` and `σ`, and
  `TauCeti.SimplicialMesh.exists_sq_cellDiam_mul_volume_le` compares the scaling factors
  `h_K² / |K|` of a cell with those of the cells touching it and of their facets.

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

/-- **Patches are bounded.** If every cell of a mesh of dimension `d ≥ 1` satisfies `h_K ≤ σ ρ_K`,
then every closed cell meets at most `(d + 1) ⌊(1 + 2σ) ^ d⌋₊` closed cells, itself included: by
conformity a cell meeting it contains one of its `d + 1` vertices. -/
theorem ncard_cells_inter_nonempty_le
    (hσ : ∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) (i : Fin M.numCells) :
    {j | ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty}.ncard ≤
      (d + 1) * ⌊(1 + 2 * σ) ^ d⌋₊ := by
  have hsub : {j | ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty} ⊆
      ⋃ a : Fin (d + 1), {j | (M.cell i).points a ∈ (M.cell j).closedInterior} := by
    intro j hj
    rw [mem_ofPred_eq, M.conforming, convexHull_nonempty_iff] at hj
    obtain ⟨_, ⟨a, rfl⟩, b, hb⟩ := hj
    exact mem_iUnion.2 ⟨a, hb ▸ (M.cell j).point_mem_closedInterior b⟩
  calc _ ≤ (⋃ a : Fin (d + 1), {j | (M.cell i).points a ∈ (M.cell j).closedInterior}).ncard :=
        ncard_le_ncard hsub
    _ ≤ ∑ a : Fin (d + 1), {j | (M.cell i).points a ∈ (M.cell j).closedInterior}.ncard := by
        exact ncard_iUnion_le_of_fintype _
    _ ≤ ∑ _a : Fin (d + 1), ⌊(1 + 2 * σ) ^ d⌋₊ :=
        Finset.sum_le_sum fun a _ ↦ M.ncard_cells_meeting_le hσ _
    _ = _ := by simp

open scoped Classical in
/-- **From patches to the whole mesh.** Let every cell of a mesh of dimension `d ≥ 1` satisfy
`h_K ≤ σ ρ_K`, let `1 ≤ r`, and let `x, y ≥ 0` be families indexed by the cells. If each `x_K` is at
most `C` times the sum of the `y_{K'}` over the cells `K'` meeting `K`, then
`∑_K x_K ^ r ≤ C ^ r N ^ (r - 1) N ∑_K y_K ^ r`, where `N = (d + 1) ⌊(1 + 2σ) ^ d⌋₊` bounds the
number of cells meeting a cell. -/
theorem sum_rpow_le_of_le_sum_inter_nonempty
    (hσ : ∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) {C : ℝ} {x y : Fin M.numCells → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j) {r : ℝ} (hr : 1 ≤ r)
    (h : ∀ i, x i ≤ C * ∑ j with ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty,
      y j) :
    ∑ i, x i ^ r ≤ C ^ r * ((((d + 1) * ⌊(1 + 2 * σ) ^ d⌋₊ : ℕ) : ℝ) ^ (r - 1) *
      ((d + 1) * ⌊(1 + 2 * σ) ^ d⌋₊ : ℕ)) * ∑ j, y j ^ r := by
  have hr₀ : r ≠ 0 := by linarith
  have hsum (i : Fin M.numCells) : 0 ≤ ∑ j with
      ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty, y j :=
    Finset.sum_nonneg fun j _ ↦ hy j
  obtain hC | hC := lt_or_ge C 0
  · -- For negative `C` both families vanish, since every cell meets itself.
    have hs (i : Fin M.numCells) := le_antisymm
      (nonpos_of_mul_nonneg_right ((hx i).trans (h i)) hC) (hsum i)
    have hx₀ (i : Fin M.numCells) : x i = 0 :=
      le_antisymm ((h i).trans_eq (by rw [hs i, mul_zero])) (hx i)
    have hy₀ (i : Fin M.numCells) : y i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hy j).1 (hs i) i (Finset.mem_filter.2
        ⟨Finset.mem_univ _, M.nonempty_closedInterior_inter_self i⟩)
    simp [hx₀, hy₀, Real.zero_rpow hr₀]
  have hcard (i : Fin M.numCells) : (Finset.univ.filter fun j ↦
      ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty).card ≤
        (d + 1) * ⌊(1 + 2 * σ) ^ d⌋₊ := by
    simpa [← ncard_coe_finset] using M.ncard_cells_inter_nonempty_le hσ i
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.sum_rpow_sum_filter_le
    (s := Finset.univ) (t := Finset.univ)
    (fun i j ↦ ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty)
    (fun i _ ↦ hcard i) (fun j _ ↦ by simpa only [inter_comm] using hcard j)
    (fun j _ ↦ hy j) hr) (Real.rpow_nonneg hC r))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← Real.mul_rpow hC (hsum i)]
  exact Real.rpow_le_rpow (hx i) (h i) (by linarith)

/-- On shape-regular meshes, a bound by `A` times the maximum on each closed-cell patch
gives a global ℓʳ bound for `1 ≤ r` with a factor depending only on the dimension and
shape bound `σ`. -/
theorem exists_patch_bound (σ : ℝ) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ {r : ℝ}, 1 ≤ r → ∀ M : SimplicialMesh d,
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) →
      ∀ (x y : Fin M.numCells → ℝ), (∀ i, 0 ≤ x i) → (∀ i, 0 ≤ y i) →
      ∀ {X Y A : ℝ}, X ^ r = ∑ i, x i ^ r → Y ^ r = ∑ i, y i ^ r → 0 ≤ Y → 0 ≤ A →
      (∀ i B, (∀ j, ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty →
        y j ≤ B) → x i ≤ A * B) → X ≤ N * A * Y := by
  classical
  let N := (d + 1) * ⌊(1 + 2 * σ) ^ d⌋₊
  refine ⟨N, by positivity, fun {r} hr M hσ x y hx hy X Y A hX hY hY₀ hA h ↦ ?_⟩
  have hb := M.sum_rpow_le_of_le_sum_inter_nonempty hσ hx hy hr
    (C := A) fun i ↦ h i _ fun j hj ↦ Finset.single_le_sum
      (f := y) (fun _ _ ↦ hy _) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  rw [← hX, ← hY, ← Real.rpow_eq_rpow_sub_one_mul (Nat.cast_nonneg _) hr₀.ne',
    mul_comm (A ^ r), ← Real.mul_rpow (Nat.cast_nonneg _) hA,
    ← Real.mul_rpow (by positivity) hY₀] at hb
  exact le_of_not_gt fun hlt ↦ hb.not_gt (Real.rpow_lt_rpow (by positivity) hlt hr₀)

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

/-- Across a facet, the weight `|K| / h_K²` for jumps of cell values is controlled by
the weight on the neighbouring cell using only the neighbour's shape constant. -/
theorem SharesFacet.volume_div_cellDiam_sq_le {M : SimplicialMesh d} {i j : Fin M.numCells}
    (h : M.SharesFacet i j) (hd : 2 ≤ d)
    (hσ : (M.cell j).cellDiam ≤ σ * (M.cell j).cellInball) :
    (M.cell i).volume / (M.cell i).cellDiam ^ 2 ≤
      σ ^ 2 * ((M.cell j).volume / (M.cell j).cellDiam ^ 2) := by
  obtain ⟨a, b, hab⟩ := M.sharesFacet_iff_exists_neighborFacet_eq_some.mp h
  have hv := M.volume_faceOpposite_eq_of_neighborFacet_eq_some hab
  have hσ' := (M.cell j).pos_of_cellDiam_le_mul_cellInball hσ
  have hi := (M.cell i).height_le_cellDiam a
  have hj := (M.cell j).cellDiam_le_mul_height hσ b
  rw [← mul_div_assoc, div_le_div_iff₀ (sq_pos_of_pos (M.cell i).cellDiam_pos)
    (sq_pos_of_pos (M.cell j).cellDiam_pos), (M.cell i).volume_eq a, (M.cell j).volume_eq b, hv,
    sq (M.cell j).cellDiam]
  have hpos := (M.cell j).cellDiam_pos
  have hpos' := (M.cell i).cellDiam_pos
  calc
    _ ≤ (d : ℝ)⁻¹ * (M.cell i).cellDiam * ((M.cell i).faceOpposite a).volume *
        (σ * (M.cell j).height b * (σ * (M.cell i).cellDiam)) := by
      gcongr
      exact h.symm.cellDiam_le_mul_cellDiam hd hσ
    _ = _ := by ring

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

/-- **Neighbouring cells, uniformly.** For every `d ≥ 1` and `σ` there is `κ ≥ 1` such that on every
mesh of dimension `d` with connected stars whose cells satisfy `h_K ≤ σ ρ_K`, two cells that meet
have `h_{K_i} ≤ κ h_{K_j}`, provided that `d ≥ 2` or the two cells are the same. The second case
lets estimates that involve only one cell in dimension one use the same constant. -/
theorem exists_cellDiam_le_mul_cellDiam_of_inter_nonempty (σ : ℝ) :
    ∃ κ : ℝ, 1 ≤ κ ∧ ∀ M : SimplicialMesh d,
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) → M.HasConnectedStars →
      ∀ {i j : Fin M.numCells}, i = j ∨ 2 ≤ d →
        ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty →
        (M.cell i).cellDiam ≤ κ * (M.cell j).cellDiam := by
  refine ⟨max (σ ^ (⌊(1 + 2 * σ) ^ d⌋₊ - 1)) 1, le_max_right _ _, fun M hσ hM i j h hij ↦ ?_⟩
  obtain rfl | hd := h
  · exact le_mul_of_one_le_left (M.cell i).cellDiam_nonneg (le_max_right _ _)
  · exact (M.cellDiam_le_pow_mul_cellDiam_of_inter_nonempty hd hσ hM hij).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (M.cell j).cellDiam_nonneg)

open MeasureTheory in
/-- On a shape-regular mesh with connected stars, the `d`th power of a cell's diameter is
bounded by a multiple of the volume of any touching cell when `d ≥ 2`, and of its own volume
in every positive dimension. The constant depends only on `d` and `σ`. -/
theorem exists_cellDiam_pow_le_mul_volume (σ : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ M : SimplicialMesh d,
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) → M.HasConnectedStars →
      ∀ {i j : Fin M.numCells}, i = j ∨ 2 ≤ d →
        ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty →
        (M.cell i).cellDiam ^ d ≤ B * volume.real (M.cell j).closedInterior := by
  obtain ⟨κ, hκ, hcmp⟩ := exists_cellDiam_le_mul_cellDiam_of_inter_nonempty (d := d) σ
  let V := volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hV : 0 < V := measureReal_ball_pos volume _ one_pos
  have _hk := zero_le_one.trans hκ
  refine ⟨(κ * |σ| * 2) ^ d / V, by positivity, fun M hσ hM i j h hij ↦ ?_⟩
  have hdiam : (M.cell i).cellDiam ≤ κ * |σ| * 2 * (M.cell j).inradius := by
    rw [mul_assoc _ 2, ← Affine.Simplex.cellInball_def, mul_assoc]
    apply (hcmp M hσ hM h hij).trans
    gcongr
    exact (hσ j).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (M.cell j).cellInball_pos.le)
  have hball := ((M.cell j).ball_incenter_inradius_subset_interior
    (M.affineSpan_cell_eq_top j)).trans (M.cell j).interior_subset_closedInterior
  have hvol := measureReal_mono (μ := volume) hball
    (M.cell j).isCompact_closedInterior.measure_lt_top.ne
  rw [Measure.addHaar_real_ball_of_pos _ _ (M.cell j).inradius_pos,
    finrank_euclideanSpace_fin] at hvol
  apply (pow_le_pow_left₀ (M.cell i).cellDiam_nonneg hdiam d).trans
  rw [mul_pow, div_mul_eq_mul_div, le_div_iff₀ hV, mul_assoc]
  exact mul_le_mul_of_nonneg_left hvol (by positivity)

/-- **Comparison of touching cells.** On a shape-regular mesh with connected stars, let the cells
`K_i` and `K_j` touch, and let `d ≥ 2` or `i = j`. Then `h_i² |K_j| ≤ C h_j² |K_i|`, and
`h_i² |F| ≤ C h_j |K_i|` for every facet `F` of `K_j`. The constant depends only on `d` and `σ`. -/
theorem exists_sq_cellDiam_mul_volume_le (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : SimplicialMesh d,
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) → M.HasConnectedStars →
      ∀ i j : Fin M.numCells, i = j ∨ 2 ≤ d →
        ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty →
        (M.cell i).cellDiam ^ 2 * (M.cell j).volume ≤
            C * (M.cell j).cellDiam ^ 2 * (M.cell i).volume ∧
          ∀ a, (M.cell i).cellDiam ^ 2 * ((M.cell j).faceOpposite a).volume ≤
            C * (M.cell j).cellDiam * (M.cell i).volume := by
  obtain ⟨κ, hκ, hcmp⟩ := exists_cellDiam_le_mul_cellDiam_of_inter_nonempty (d := d) σ
  obtain ⟨B, hB, hvol⟩ := exists_cellDiam_pow_le_mul_volume (d := d) σ
  obtain ⟨S, hS, hsize⟩ := Simplex.exists_cellSize_le_and_cellDiam_le d σ
  have hvol_le (K : Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
      K.volume ≤ S ^ d * K.cellDiam ^ d := by
    rw [K.volume_eq_volume_real_closedInterior (by simp), ← K.cellSize_pow, ← mul_pow]
    exact pow_le_pow_left₀ K.cellSize_nonneg (hsize K).1 d
  let C := κ ^ 2 * (S ^ d * B)
  have _hC : 0 ≤ C := by positivity
  refine ⟨C + |σ| * d * C, by positivity, fun M hσ hM i j h hij ↦ ?_⟩
  have hi := (M.cell i).cellDiam_nonneg
  have hj := (M.cell j).cellDiam_pos
  have _hvi := (M.cell i).volume_pos
  have h₁ : (M.cell i).cellDiam ^ 2 * (M.cell j).volume ≤
      C * (M.cell j).cellDiam ^ 2 * (M.cell i).volume := by
    have h₂ := hvol M hσ hM (h.imp_left Eq.symm) (inter_comm _ _ ▸ hij)
    rw [← (M.cell i).volume_eq_volume_real_closedInterior (by simp)] at h₂
    calc _ ≤ (κ * (M.cell j).cellDiam) ^ 2 * (S ^ d * (B * (M.cell i).volume)) := by
          gcongr
          · exact hcmp M hσ hM h hij
          · exact (hvol_le _).trans (mul_le_mul_of_nonneg_left h₂ (by positivity))
      _ = _ := by ring
  have hfacet_le (j a) : (M.cell j).cellDiam * ((M.cell j).faceOpposite a).volume ≤
      σ * d * (M.cell j).volume := by
    simpa only [Simplex.volume_eq_euclideanHausdorffMeasure_real_closedInterior] using
      (M.cell j).cellDiam_mul_euclideanHausdorffMeasure_real_closedInterior_le (hσ j) a
  refine ⟨h₁.trans ?_, fun a ↦ le_of_mul_le_mul_left ?_ hj⟩
  · gcongr
    exact le_add_of_nonneg_right (by positivity)
  · calc _ = (M.cell i).cellDiam ^ 2 *
          ((M.cell j).cellDiam * ((M.cell j).faceOpposite a).volume) := by ring
      _ ≤ (M.cell i).cellDiam ^ 2 * (|σ| * d * (M.cell j).volume) := by
          have := (M.cell j).volume_pos.le
          refine mul_le_mul_of_nonneg_left ((hfacet_le j a).trans ?_)
            (sq_nonneg _)
          gcongr
          exact le_abs_self σ
      _ = |σ| * d * ((M.cell i).cellDiam ^ 2 * (M.cell j).volume) := by ring
      _ ≤ |σ| * d * (C * (M.cell j).cellDiam ^ 2 * (M.cell i).volume) := by gcongr
      _ ≤ _ := by
          have : 0 ≤ C * (M.cell j).cellDiam ^ 2 * (M.cell i).volume := by positivity
          linarith

end TauCeti.SimplicialMesh
