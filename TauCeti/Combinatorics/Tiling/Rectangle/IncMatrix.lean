/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.SpanningTree
public import TauCeti.Combinatorics.Graph.Orientation.Cochains
public import TauCeti.Combinatorics.Tiling.Rectangle.SmithNetwork
import TauCeti.Combinatorics.Tiling.Rectangle.Connected
import TauCeti.Combinatorics.Tiling.Rectangle.Kirchhoff
import TauCeti.Combinatorics.Tiling.Rectangle.Resistance

/-!
# Counting spanning trees of a Smith network tile by tile

The incidence matrix `B` of a finite rectangle tiling has a row for each tile and a column for each
segment. The row of a tile is `1` at the segment above the tile, `-1` at the segment below it, and
`0` elsewhere. Parallel wires keep separate rows, so `B` is the incidence matrix of the Smith
multigraph, and it is read off the coordinates of the tiles.

* `TauCeti.RectTiling.laplacian_smithNetwork`: the Laplacian of the Smith network is
  `Bᵀ diag(a / b) B`.
* `TauCeti.RectTiling.sum_prod_edgeCond_smithNetwork_eq_det`: hence the total weight `C` of the
  spanning trees is the determinant of `Aᵀ diag(a / b) A`, where `A` is `B` without the column of
  one segment. For a tiling by squares it is the integer `det (Aᵀ A)`
  (`TauCeti.RectTiling.sum_prod_edgeCond_smithNetwork_eq_intCast_det`).
* `TauCeti.RectTiling.sum_rootedForests_smithNetwork`: the spanning forests rooted at the top and
  the bottom edge have total weight `(H / W) C`.
* `TauCeti.RectTiling.sum_prod_edgeCond_smithNetwork_eq_numSpanningTrees`: in a perfect squared
  rectangle no two wires are parallel, so all edges have conductance `1`
  (`TauCeti.RectTiling.smithNetwork_cond_eq_one_of_adj`) and `C` is the number of spanning trees.

## References

* R. L. Brooks, C. A. B. Smith, A. H. Stone and W. T. Tutte, *The dissection of rectangles
  into squares*, Duke Math. J. 7 (1940), 312–340, §1.1 for the network of a tiling, and (2.13),
  p. 316, and (3.13), p. 318, for the number `C` of its spanning trees.
-/

public section

noncomputable section

open Finset Matrix SimpleGraph

namespace TauCeti

namespace RectTiling

variable {ι : Type*} (D : RectTiling ι)

/-! ### The incidence matrix -/

/-- The incidence matrix of the tiles of a tiling and its segments: the row of a tile is `1` at the
segment above the tile, `-1` at the segment below it, and `0` elsewhere. It is the signed incidence
matrix of the maps sending a tile to its top and its bottom segment. -/
def tileIncMatrix (R : Type*) [AddGroupWithOne R] : Matrix ι D.SmithVertex R :=
  Graph.signedIncMatrix R D.topOf D.bottomOf

section TileIncMatrix

variable {R : Type*} [AddGroupWithOne R]

variable (R) in
/-- The incidence matrix is the signed incidence matrix of the top and the bottom segments. -/
theorem tileIncMatrix_def : D.tileIncMatrix R = Graph.signedIncMatrix R D.topOf D.bottomOf := (rfl)

/-- The entry of the incidence matrix at a tile and a segment. -/
@[simp] theorem tileIncMatrix_apply (i : ι) (p : D.SmithVertex) :
    D.tileIncMatrix R i p =
      (if D.topOf i = p then 1 else 0) - if D.bottomOf i = p then 1 else 0 := by
  rw [tileIncMatrix_def, Graph.signedIncMatrix_apply]

/-- Changing the coefficient ring preserves the incidence matrix. -/
@[simp] theorem tileIncMatrix_map {R S : Type*} [NonAssocRing R] [NonAssocRing S] (φ : R →+* S) :
    (D.tileIncMatrix R).map φ = D.tileIncMatrix S := by
  rw [tileIncMatrix_def, tileIncMatrix_def, Graph.signedIncMatrix_map]

/-- Columns of the incidence matrix in terms of a numbering `e` of the segments. For a tiling given
by explicit coordinates, this writes them as an explicit matrix. -/
theorem submatrix_tileIncMatrix_symm {κ μ : Type*} [DecidableEq κ] (e : D.SmithVertex ≃ κ)
    (g : μ → κ) : (D.tileIncMatrix R).submatrix id (e.symm ∘ g) =
      of fun i j => (if e (D.topOf i) = g j then 1 else 0) -
        if e (D.bottomOf i) = g j then 1 else 0 := by
  ext i j
  simp [tileIncMatrix_apply, e.eq_symm_apply]

end TileIncMatrix

variable [Fintype ι]

/-- **The Laplacian tile by tile.** The Laplacian of the Smith network is `Bᵀ diag(a / b) B` for
the incidence matrix `B` of the tiles and the segments. -/
theorem laplacian_smithNetwork [DecidableEq ι] : D.smithNetwork.laplacian =
    (D.tileIncMatrix ℝ)ᵀ * diagonal D.aspectRatio * D.tileIncMatrix ℝ := by
  ext p q
  have hL : D.smithNetwork.laplacian p q =
      (D.smithNetwork.laplacian *ᵥ Pi.single q 1) p := by simp
  rw [hL, ElectricalNetwork.laplacian_mulVec_apply]
  simp only [smithNetwork_cond]
  rw [D.sum_smithCond_mul p fun r =>
      (Pi.single q 1 : D.SmithVertex → ℝ) p - (Pi.single q 1 : D.SmithVertex → ℝ) r,
    Matrix.mul_apply, sum_filter, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have h := D.topOf_ne_bottomOf i
  simp only [mul_diagonal, transpose_apply, tileIncMatrix_apply, Pi.single_apply]
  grind

/-! ### Spanning trees and forests -/

section SpanningTrees

variable [DecidableRel D.smithNetwork.graph.Adj]

section Determinant

variable {κ μ : Type*} [Fintype μ] [DecidableEq μ] {g : μ → κ} {k : κ}

/-- **Spanning trees as a determinant.** Number the segments of a tiling by `κ`, and let `g` run
through all numbers but `k`. Let `A` be the incidence matrix of the tiles and the segments with the
column of segment `k` deleted, so that column `j` of `A` is that of segment `g j`. Then the total
weight of the spanning trees of the Smith network is `det (Aᵀ diag(a / b) A)`. -/
theorem sum_prod_edgeCond_smithNetwork_eq_det [DecidableEq ι] (e : D.SmithVertex ≃ κ)
    (hg : Function.Injective g) (hk : Set.range g = {k}ᶜ) :
    ∑ T ∈ D.smithNetwork.graph.spanningTrees, ∏ e ∈ T, D.smithNetwork.edgeCond e =
      (((D.tileIncMatrix ℝ).submatrix id (e.symm ∘ g))ᵀ * diagonal D.aspectRatio *
        (D.tileIncMatrix ℝ).submatrix id (e.symm ∘ g)).det := by
  have hmem (l : κ) : l ∈ Set.range g ↔ l ≠ k := by simp [hk]
  let e' : μ ≃ {p // p ≠ e.symm k} := ((Equiv.ofInjective g hg).trans
    (Equiv.subtypeEquivRight hmem)).trans
      (e.symm.subtypeEquiv fun _ => e.symm.injective.ne_iff.symm)
  have he' : Subtype.val ∘ e' = e.symm ∘ g := by
    ext j
    simp [e']
  -- Number the rows and the columns of the grounded Laplacian by `μ`.
  have hgrounded : (D.smithNetwork.groundedLaplacian (e.symm k)).submatrix e' e' =
      D.smithNetwork.laplacian.submatrix (e.symm ∘ g) (e.symm ∘ g) := by
    rw [ElectricalNetwork.groundedLaplacian_def, submatrix_submatrix, he']
  rw [← D.smithNetwork.det_groundedLaplacian (e.symm k), ← det_submatrix_equiv_self e', hgrounded,
    laplacian_smithNetwork, submatrix_mul _ _ _ id _ Function.bijective_id,
    submatrix_mul _ _ _ id _ Function.bijective_id, submatrix_id_id, transpose_submatrix]

/-- **Spanning trees of a squared rectangle.** For a tiling by squares, the total weight of the
spanning trees of the Smith network is the integer `det (Aᵀ A)`, where `A` is the incidence
matrix of the tiles and the segments with the column of one segment deleted, as in
`TauCeti.RectTiling.sum_prod_edgeCond_smithNetwork_eq_det`. -/
theorem sum_prod_edgeCond_smithNetwork_eq_intCast_det (hD : ∀ i, D.a i = D.b i)
    (e : D.SmithVertex ≃ κ) (hg : Function.Injective g) (hk : Set.range g = {k}ᶜ) :
    ∑ T ∈ D.smithNetwork.graph.spanningTrees, ∏ e ∈ T, D.smithNetwork.edgeCond e =
      ((((D.tileIncMatrix ℤ).submatrix id (e.symm ∘ g))ᵀ *
        (D.tileIncMatrix ℤ).submatrix id (e.symm ∘ g)).det : ℤ) := by
  classical
  have h1 : D.aspectRatio = fun _ => 1 := funext fun i => by
    rw [aspectRatio_apply, hD, div_self (D.b_pos i).ne']
  rw [D.sum_prod_edgeCond_smithNetwork_eq_det e hg hk, h1, diagonal_one, Matrix.mul_one,
    ← D.tileIncMatrix_map (Int.castRingHom ℝ), submatrix_map, ← transpose_map, ← Matrix.map_mul,
    ← Int.coe_castRingHom, RingHom.map_det, RingHom.mapMatrix_apply]

end Determinant

/-- **Forests rooted at the two edges.** The spanning forests of the Smith network rooted at the
top and the bottom edge have total weight `H / W` times that of the spanning trees. -/
theorem sum_rootedForests_smithNetwork {i₀ j₀ : ι} (hi₀ : D.y i₀ + D.b i₀ = D.H)
    (hj₀ : D.y j₀ = 0) :
    ∑ F ∈ D.smithNetwork.graph.rootedForests {D.topOf i₀, D.bottomOf j₀},
        ∏ e ∈ F, D.smithNetwork.edgeCond e =
      D.H / D.W * ∑ T ∈ D.smithNetwork.graph.spanningTrees,
        ∏ e ∈ T, D.smithNetwork.edgeCond e := by
  have hne : D.topOf i₀ ≠ D.bottomOf j₀ := ne_of_apply_ne D.level <| by
    rw [level_topOf, level_bottomOf, hi₀, hj₀]
    exact D.H_pos.ne'
  rw [← D.effResistance_smithNetwork hi₀ hj₀,
    D.smithNetwork.effResistance_eq_sum_rootedForests_div hne,
    div_mul_cancel₀ _ (D.smithNetwork.sum_prod_edgeCond_pos_iff.2 D.smithNetwork_connected).ne']

end SpanningTrees

/-! ### Perfect squared rectangles -/

/-- In a perfect squared rectangle, the total weight of the spanning trees of the Smith network is
their number. -/
theorem sum_prod_edgeCond_smithNetwork_eq_numSpanningTrees
    [DecidableRel D.smithNetwork.graph.Adj] (hD : ∀ i, D.a i = D.b i)
    (hinj : Function.Injective D.a) :
    ∑ T ∈ D.smithNetwork.graph.spanningTrees, ∏ e ∈ T, D.smithNetwork.edgeCond e =
      D.smithNetwork.graph.numSpanningTrees :=
  D.smithNetwork.sum_prod_edgeCond_eq_numSpanningTrees_of_cond_eq_one fun _ _ =>
    D.smithNetwork_cond_eq_one_of_adj hD hinj

end RectTiling

end TauCeti
