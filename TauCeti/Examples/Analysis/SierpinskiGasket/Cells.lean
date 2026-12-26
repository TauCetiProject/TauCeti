/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SierpinskiGasket.Barycentric
public import TauCeti.Analysis.SierpinskiGasket.LevelGraph
public import TauCeti.Analysis.SierpinskiGasket.CellSeparation
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import TauCeti.Analysis.Convex.Midpoint.Basic
import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.Hutchinson
import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.Similarity.Basic

/-!
# The solid triangle and the cells of the Sierpiński gasket

Worked checks of two facts about the Sierpiński gasket with corners `p₀, p₁, p₂`. Let `T` be the
solid triangle with these corners and `qᵢ` the midpoint of the side opposite `pᵢ`.

* *The gasket is not the solid triangle.* The gasket is the closure of the vertices of its
  approximating graphs, for every set `K` that is an attractor of the Sierpiński system
  (`closure_vertexSet`). The triangle `T` is compact, nonempty, mapped into itself by the system,
  and contains all the vertices, but it is not an attractor (`not_isAttractor_convexHull`): its
  three images miss exactly the open triangle with corners `q₀, q₁, q₂`
  (`convexHull_sdiff_iUnion_cellMap_image`). The closure of the vertices is strictly smaller than
  `T` (`closure_vertexSet_ssubset_convexHull`), so the attractor hypothesis is needed.
* *The separation of cells is sharp.* Disjoint cells of level `m` are at least the altitude
  `(√3 / 2) (1 / 2)^m` of a cell apart (`le_dist_of_disjoint_wordMap_image`). For `m ≥ 2` this
  distance is attained (`isLeast_dist_of_disjoint_wordMap_image`), by a corner of one cell and the
  midpoint of a side of the other. For `m ≤ 1` there are no disjoint cells
  (`not_disjoint_wordMap_image_of_length_le_one`).

## References

* J. Kigami, *Harmonic calculus on p.c.f. self-similar sets*, Trans. Amer. Math. Soc. 335
  (1993), 721–755, Example 8.2.
-/

public section

noncomputable section

namespace TauCeti.Examples.SierpinskiGasketCells

open TauCeti SierpinskiGasket Set

/-! ### The solid triangle is not an attractor -/

/-- The image of the solid triangle under `cellMap i` is the part of the triangle where the
barycentric coordinate of the corner `pᵢ` is at least `1 / 2`. -/
theorem mem_cellMap_image_convexHull_iff {i : Fin 3} {x : Plane} :
    x ∈ cellMap i '' convexHull ℝ (range corner) ↔
      x ∈ convexHull ℝ (range corner) ∧ 1 / 2 ≤ cornerBasis.coord i x := by
  rw [← coe_cornerBasis, cornerBasis.convexHull_eq_nonneg_coord]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨fun j ↦ ?_, ?_⟩
    · rw [coord_cornerBasis_cellMap]
      have := hy j
      split_ifs <;> linarith
    · rw [coord_cornerBasis_cellMap, ite_eq_left rfl]
      linarith [hy i]
  · rintro ⟨hx, hi⟩
    obtain ⟨y, rfl⟩ : ∃ y, cellMap i y = x := ⟨(2 : ℝ) • x - corner i, by
      rw [cellMap_apply, midpoint_eq_smul_add, invOf_eq_inv]; module⟩
    refine ⟨y, fun j ↦ ?_, rfl⟩
    have hj := hx j
    rw [coord_cornerBasis_cellMap] at hj hi
    rw [ite_eq_left rfl] at hi
    split_ifs at hj with h
    · subst h
      linarith
    · linarith

/-- The points of the solid triangle outside its three images are those whose barycentric
coordinates are all less than `1 / 2`. -/
theorem convexHull_sdiff_iUnion_cellMap_image_eq_setOf :
    convexHull ℝ (range corner) \ ⋃ i, cellMap i '' convexHull ℝ (range corner) =
      {x | ∀ i, cornerBasis.coord i x < 1 / 2} := by
  ext x
  simp only [mem_sdiff, mem_iUnion, mem_cellMap_image_convexHull_iff, not_exists, not_and, not_le,
    mem_ofPred_eq]
  refine ⟨fun h i ↦ h.2 i h.1, fun h ↦ ⟨?_, fun i _ ↦ h i⟩⟩
  rw [← coe_cornerBasis, cornerBasis.convexHull_eq_nonneg_coord]
  have hs := cornerBasis.sum_coord_apply_eq_one x
  rw [Fin.sum_univ_three] at hs
  intro i
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h 2
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith

/-- The midpoints of the sides, as an affine basis of the plane: the image of the corners under
`x ↦ (p₀ + p₁ + p₂ - x) / 2`. -/
private def midpointBasis : AffineBasis (Fin 3) ℝ Plane :=
  ((1 / 2 : ℝ) • ∑ j, corner j) +ᵥ (Units.mk0 (-1 / 2 : ℝ) (by norm_num) • cornerBasis)

private theorem midpointBasis_apply (i : Fin 3) :
    midpointBasis i = midpoint ℝ (corner (i + 1)) (corner (i + 2)) := by
  simp only [midpointBasis, FunLike.coe_vadd, FunLike.coe_smul, Pi.vadd_apply, Pi.smul_apply,
    coe_cornerBasis, vadd_eq_add, Units.smul_mk0, midpoint_eq_smul_add, invOf_eq_inv,
    Fin.sum_univ_three]
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceAdd,
    zero_add] <;> module

private theorem coord_midpointBasis (i : Fin 3) (x : Plane) :
    midpointBasis.coord i x = 1 - 2 * cornerBasis.coord i x := by
  have h : midpointBasis.coord i = AffineMap.const ℝ Plane 1 - (2 : ℝ) • cornerBasis.coord i := by
    refine AffineMap.ext_on midpointBasis.tot ?_
    rintro _ ⟨j, rfl⟩
    rw [AffineBasis.coord_apply, midpointBasis_apply]
    simp only [FunLike.coe_sub, FunLike.coe_smul, AffineMap.coe_const, Pi.sub_apply,
      Pi.smul_apply, Function.const_apply, AffineMap.map_midpoint, midpoint_eq_add_div_two,
      coord_cornerBasis_corner, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> norm_num
  simp [h]

/-- **What the three images of the solid triangle miss.** The points of the solid triangle outside
its images under the three cell maps form the open triangle whose corners are the midpoints of the
sides. -/
theorem convexHull_sdiff_iUnion_cellMap_image :
    convexHull ℝ (range corner) \ ⋃ i, cellMap i '' convexHull ℝ (range corner) =
      interior (convexHull ℝ
        (range fun i : Fin 3 ↦ midpoint ℝ (corner (i + 1)) (corner (i + 2)))) := by
  rw [convexHull_sdiff_iUnion_cellMap_image_eq_setOf,
    ← funext midpointBasis_apply, midpointBasis.interior_convexHull]
  ext x
  simp only [mem_ofPred_eq, coord_midpointBasis]
  exact forall_congr' fun i ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- **The solid triangle is not an attractor of the Sierpiński system.** -/
theorem not_isAttractor_convexHull : ¬sierpinskiIFS.IsAttractor (convexHull ℝ (range corner)) := by
  intro h
  have hne := interior_convexHull_nonempty_iff_affineSpan_eq_top.2 midpointBasis.tot
  have he := h.iUnion_image_eq
  simp only [sierpinskiIFS_apply] at he
  rw [funext midpointBasis_apply, ← convexHull_sdiff_iUnion_cellMap_image, he, sdiff_self] at hne
  exact not_nonempty_empty hne

/-- Every attractor of the Sierpiński system is strictly smaller than the solid triangle. -/
theorem ssubset_convexHull_of_isAttractor {K : Set Plane} (hK : sierpinskiIFS.IsAttractor K) :
    K ⊂ convexHull ℝ (range corner) :=
  (subset_convexHull_of_isAttractor hK).ssubset_of_ne fun h ↦ not_isAttractor_convexHull (h ▸ hK)

/-- **The vertices are not dense in the solid triangle**: their closure is strictly smaller. So
`closure_vertexSet`, that an attractor is the closure of the vertices, fails for the solid
triangle, a compact nonempty set that contains the vertices. -/
theorem closure_vertexSet_ssubset_convexHull :
    closure vertexSet ⊂ convexHull ℝ (range corner) := by
  obtain ⟨K, hK, -⟩ := sierpinskiIFS.existsUnique_isAttractor
  exact closure_vertexSet hK ▸ ssubset_convexHull_of_isAttractor hK

/-! ### The distance of disjoint cells -/

/-- Any two cells of level at most `1` have a common point. -/
theorem not_disjoint_wordMap_image_of_length_le_one {K : Set Plane} (hK : ∀ i, corner i ∈ K)
    {w v : List (Fin 3)} (hlen : w.length = v.length) (hw : w.length ≤ 1) :
    ¬Disjoint (sierpinskiIFS.wordMap w '' K) (sierpinskiIFS.wordMap v '' K) := by
  match w, v with
  | [], [] => simpa using ⟨corner 0, hK 0⟩
  | [i], [j] =>
    refine not_disjoint_iff.2 ⟨cellMap i (corner j), ⟨corner j, hK j, by simp⟩, corner i, hK i, ?_⟩
    simpa using cellMap_corner_comm j i
  | [], _ :: _ => simp at hlen
  | _ :: _, [] => simp at hlen
  | _ :: _ :: _, _ => simp at hw
  | [_], _ :: _ :: _ => simp at hlen

/-- The corner `F₀ F₁ p₂` of one cell of level `2` and the midpoint `F₂ F₀ F₀ p₁` of a side of
another are at distance `√3 / 8`, the altitude of a cell of level `2`. -/
private theorem dist_cellMap_corner_cellMap_midpoint :
    dist (cellMap 0 (cellMap 1 (corner 2))) (cellMap 2 (cellMap 0 (cellMap 0 (corner 1)))) =
      Real.sqrt 3 / 2 * (1 / 2) ^ 2 := by
  have h₀ : cellMap 0 (cellMap 1 (corner 2)) 0 =
      cellMap 2 (cellMap 0 (cellMap 0 (corner 1))) 0 := by
    norm_num [midpoint_eq_smul_add]
  have h₁ : cellMap 2 (cellMap 0 (cellMap 0 (corner 1))) 1 =
      cellMap 0 (cellMap 1 (corner 2)) 1 + Real.sqrt 3 / 2 * (1 / 2) ^ 2 := by
    simp only [cellMap_apply, midpoint_eq_smul_add, invOf_eq_inv, PiLp.smul_apply, PiLp.add_apply,
      corner_apply_one, smul_eq_mul]
    simp
    ring
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, h₀, h₁, dist_self, dist_self_add_right,
    zero_pow two_ne_zero, zero_add, Real.sqrt_sq (norm_nonneg _),
    Real.norm_of_nonneg (by positivity)]

private theorem disjoint_wordMap_image {K : Set Plane} (hK : K ⊆ convexHull ℝ (range corner))
    (u : List (Fin 3)) :
    Disjoint (sierpinskiIFS.wordMap (u ++ [0, 1]) '' K)
      (sierpinskiIFS.wordMap (u ++ [2, 0]) '' K) := by
  simp only [IFS.wordMap_append, image_comp]
  rw [disjoint_image_iff (wordMap_injective u), disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
  simp only [IFS.wordMap_cons, IFS.wordMap_nil, Function.comp_apply, id_eq,
    sierpinskiIFS_apply] at he
  have hT (i : Fin 3) : MapsTo (cellMap i) (convexHull ℝ (range corner))
      (convexHull ℝ (range corner)) := sierpinskiIFS_apply i ▸ mapsTo_sierpinskiIFS_convexHull i
  have h := ((cellMap_eq_cellMap_iff (by decide) (hT 0 (hK hy)) (hT 1 (hK hx))).1 he).2
  exact absurd ((corner_mem_wordMap_image_convexHull_iff (w := [1])).1
    ⟨x, hK hx, by simpa using h⟩) (by decide)

private theorem isSimilarity_sierpinskiIFS : sierpinskiIFS.IsSimilarity where
  dist_image i x y := by
    rw [sierpinskiIFS_apply, dist_cellMap, sierpinskiIFS_ratio]
    norm_num
    ring

/-- **The separation of disjoint cells is sharp.** For `m ≥ 2`, the least distance between points
of two disjoint cells of level `m` is the altitude `(√3 / 2) (1 / 2)^m` of a cell. Here the cells
are the images of any set `K` between the vertices of level `1` and the solid triangle, for
instance the gasket or the triangle itself. -/
theorem isLeast_dist_of_disjoint_wordMap_image {K : Set Plane}
    (hV : (vertices 1 : Set Plane) ⊆ K) (hK : K ⊆ convexHull ℝ (range corner)) {m : ℕ}
    (hm : 2 ≤ m) :
    IsLeast {d | ∃ w v : List (Fin 3), w.length = m ∧ v.length = m ∧
      Disjoint (sierpinskiIFS.wordMap w '' K) (sierpinskiIFS.wordMap v '' K) ∧
      ∃ x ∈ sierpinskiIFS.wordMap w '' K, ∃ y ∈ sierpinskiIFS.wordMap v '' K, dist x y = d}
      (Real.sqrt 3 / 2 * (1 / 2) ^ m) := by
  have hc (i : Fin 3) : corner i ∈ K := hV (corner_mem_vertices 1 i)
  constructor
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
    refine ⟨List.ofFn (fun _ : Fin n ↦ 0) ++ [0, 1], List.ofFn (fun _ : Fin n ↦ 0) ++ [2, 0],
      by simp, by simp, disjoint_wordMap_image hK _, _, mem_image_of_mem _ (hc 2), _,
      mem_image_of_mem _ (hV (cellMap_mem_vertices_succ 0 (corner_mem_vertices 0 1))), ?_⟩
    simp only [IFS.wordMap_append, Function.comp_apply, isSimilarity_sierpinskiIFS.dist_wordMap,
      IFS.wordMap_cons, IFS.wordMap_nil, id_eq, sierpinskiIFS_apply,
      dist_cellMap_corner_cellMap_midpoint, IFS.wordRatio_ofFn, sierpinskiIFS_ratio,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    push_cast
    ring
  · rintro _ ⟨w, v, hw, hv, hd, x, hx, y, hy, rfl⟩
    exact hw ▸ le_dist_of_disjoint_wordMap_image hc hK (hw.trans hv.symm) hd hx hy

/-- For `m ≥ 2`, the least distance between points of two disjoint cells of level `m` of the
gasket is `(√3 / 2) (1 / 2)^m`. -/
theorem isLeast_dist_of_isAttractor {K : Set Plane} (hK : sierpinskiIFS.IsAttractor K) {m : ℕ}
    (hm : 2 ≤ m) :
    IsLeast {d | ∃ w v : List (Fin 3), w.length = m ∧ v.length = m ∧
      Disjoint (sierpinskiIFS.wordMap w '' K) (sierpinskiIFS.wordMap v '' K) ∧
      ∃ x ∈ sierpinskiIFS.wordMap w '' K, ∃ y ∈ sierpinskiIFS.wordMap v '' K, dist x y = d}
      (Real.sqrt 3 / 2 * (1 / 2) ^ m) :=
  isLeast_dist_of_disjoint_wordMap_image
    ((vertices_subset_vertexSet 1).trans (vertexSet_subset_of_isAttractor hK))
    (subset_convexHull_of_isAttractor hK) hm

end TauCeti.Examples.SierpinskiGasketCells
