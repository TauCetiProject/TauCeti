/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.SpanningTree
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
* `TauCeti.RectTiling.smithNetwork_cond_eq_one_of_adj`: in a perfect squared rectangle no two
  wires are parallel, so all edges have conductance `1` and `C` is the number of spanning trees
  (`TauCeti.RectTiling.sum_prod_edgeCond_smithNetwork_eq_numSpanningTrees`).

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
segment above the tile, `-1` at the segment below it, and `0` elsewhere. -/
def tileIncMatrix (R : Type*) [AddGroupWithOne R] : Matrix ι D.SmithVertex R :=
  of fun i => Pi.single (D.topOf i) 1 - Pi.single (D.bottomOf i) 1

section TileIncMatrix

variable {R : Type*} [AddGroupWithOne R]

/-- The entry of the incidence matrix at a tile and a segment. -/
@[simp] theorem tileIncMatrix_apply (i : ι) (p : D.SmithVertex) :
    D.tileIncMatrix R i p =
      (if D.topOf i = p then 1 else 0) - if D.bottomOf i = p then 1 else 0 := by
  simp [tileIncMatrix, Pi.single_apply, eq_comm]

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
  rw [← D.smithNetwork.det_groundedLaplacian (e.symm k), ← det_submatrix_equiv_self e',
    ElectricalNetwork.groundedLaplacian_def, laplacian_smithNetwork, submatrix_submatrix,
    submatrix_mul _ _ _ id _ Function.bijective_id, submatrix_mul _ _ _ id _ Function.bijective_id,
    submatrix_id_id, transpose_submatrix]
  congr 1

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
  have hB : D.tileIncMatrix ℝ = (D.tileIncMatrix ℤ).map (Int.castRingHom ℝ) := by
    ext i p
    simp [tileIncMatrix_apply]
  rw [D.sum_prod_edgeCond_smithNetwork_eq_det e hg hk, h1, diagonal_one, Matrix.mul_one,
    Int.cast_det, hB]
  congr 1
  exact (Matrix.map_mul (f := Int.castRingHom ℝ)).symm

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

/-- At most one square of a perfect squared rectangle goes from one given segment down to another,
its side being the difference of the levels. -/
private theorem downwardCond_eq_one_of_pos (hD : ∀ i, D.a i = D.b i)
    (hinj : Function.Injective D.a) {p q : D.SmithVertex} (h : 0 < D.downwardCond p q) :
    D.downwardCond p q = 1 ∧ D.level q < D.level p := by
  rw [downwardCond_def] at h ⊢
  obtain ⟨i, hi⟩ := nonempty_of_sum_ne_zero h.ne'
  obtain ⟨-, rfl, rfl⟩ := mem_filter.1 hi
  refine ⟨?_, by simpa using D.b_pos i⟩
  rw [sum_eq_single_of_mem i hi fun j hj hji => (hji (hinj ?_)).elim, aspectRatio_apply, hD,
    div_self (D.b_pos i).ne']
  have ht := congrArg D.level (mem_filter.1 hj).2.1
  have hb := congrArg D.level (mem_filter.1 hj).2.2
  rw [level_topOf, level_topOf] at ht
  rw [level_bottomOf, level_bottomOf] at hb
  rw [hD, hD]
  linarith

/-- In a perfect squared rectangle, a tiling by squares of pairwise distinct sides, adjacent
segments are joined by exactly one square, so the conductance between them is `1`. -/
theorem smithNetwork_cond_eq_one_of_adj (hD : ∀ i, D.a i = D.b i)
    (hinj : Function.Injective D.a) {p q : D.SmithVertex} (h : D.smithNetwork.graph.Adj p q) :
    D.smithNetwork.cond p q = 1 := by
  have hpos := (D.smithNetwork.graph_adj.1 h).2
  have hp := D.downwardCond_eq_one_of_pos hD hinj (p := p) (q := q)
  have hq := D.downwardCond_eq_one_of_pos hD hinj (p := q) (q := p)
  have := D.downwardCond_nonneg p q
  have := D.downwardCond_nonneg q p
  rw [smithNetwork_cond, smithCond_def] at hpos ⊢
  grind

/-- In a perfect squared rectangle, the total weight of the spanning trees of the Smith network is
their number. -/
theorem sum_prod_edgeCond_smithNetwork_eq_numSpanningTrees
    [DecidableRel D.smithNetwork.graph.Adj] (hD : ∀ i, D.a i = D.b i)
    (hinj : Function.Injective D.a) :
    ∑ T ∈ D.smithNetwork.graph.spanningTrees, ∏ e ∈ T, D.smithNetwork.edgeCond e =
      D.smithNetwork.graph.numSpanningTrees := by
  rw [numSpanningTrees_def, ← nsmul_one, ← sum_const]
  refine sum_congr rfl fun T hT => prod_eq_one fun e he => ?_
  have h := mem_edgeFinset.1 ((mem_spanningTrees.1 hT).1 he)
  induction e with | _ p q
  rw [ElectricalNetwork.edgeCond_mk]
  exact D.smithNetwork_cond_eq_one_of_adj hD hinj h

end RectTiling

end TauCeti
