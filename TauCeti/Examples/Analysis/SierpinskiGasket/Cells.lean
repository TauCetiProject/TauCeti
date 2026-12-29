/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SierpinskiGasket.Barycentric
public import TauCeti.Analysis.SierpinskiGasket.LevelGraph
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import TauCeti.Analysis.SierpinskiGasket.CellSeparation
import TauCeti.LinearAlgebra.AffineSpace.Basis
import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.Hutchinson

/-!
# The cells of the Sierpiński gasket: least distance, and the solid triangle

Worked checks of the geometry of the cells of the Sierpiński gasket: the bound on the distance
between disjoint cells is sharp, and the solid triangle is not an attractor. The corners are
`p₀ = (0, 0)`, `p₁ = (1, 0)`, `p₂ = (1/2, √3/2)`, the side midpoints are
`qᵢ = midpoint(pᵢ₊₁, pᵢ₊₂)`, and `T = convexHull ℝ (range corner)` is the solid triangle.

* *The distance between disjoint cells.* Two disjoint cells of level `m` are at least the altitude
  `(√3/2) (1/2)^m` of a cell apart (`le_dist_of_disjoint_wordMap_image`). This bound is attained at
  every level `m ≥ 2` (`isLeast_dist_of_disjoint_wordMap_image`): at level `2` by the corner `p₁` of
  the cell `F₀F₂` and the midpoint `q₁` of the opposite side of the cell `F₁F₀`. At levels `0` and
  `1` there are no disjoint cells (`not_disjoint_wordMap_image_of_length_le_one`).
* *The solid triangle is not the gasket.* The three cells `Fᵢ(T)` leave out of `T` exactly the open
  triangle with corners `q₀, q₁, q₂` (`iUnion_cellMap_image_convexHull`). So `T`, which is compact,
  nonempty, contains all vertices and is mapped into itself by the cell maps, is not an attractor of
  the Sierpiński system (`not_isAttractor_convexHull`), nor is it the closure of the vertex set
  (`closure_vertexSet_ssubset_convexHull`). The attractor hypothesis of `closure_vertexSet` is
  needed.

## References

* J. Kigami, *Harmonic calculus on p.c.f. self-similar sets*, Trans. Amer. Math. Soc. 335
  (1993), 721–755, Example 8.2.
-/

public section

noncomputable section

open Set

namespace TauCeti.Examples.SierpinskiGasketCells

open TauCeti SierpinskiGasket

/-! ### The least distance between disjoint cells -/

/-- Two cells of the same level `0` or `1` always meet, for any set `K` containing the corners. -/
theorem not_disjoint_wordMap_image_of_length_le_one {K : Set Plane} (hK : ∀ i, corner i ∈ K)
    {w v : List (Fin 3)} (hlen : w.length = v.length) (hw : w.length ≤ 1) :
    ¬Disjoint (sierpinskiIFS.wordMap w '' K) (sierpinskiIFS.wordMap v '' K) := by
  match w, v with
  | [], [] => exact not_disjoint_iff.2 ⟨corner 0, by simpa using hK 0⟩
  | [i], [j] =>
    refine not_disjoint_iff.2 ⟨cellMap i (corner j), ?_, ?_⟩
    · simpa using mem_image_of_mem (cellMap i) (hK j)
    · rw [cellMap_corner_comm]
      simpa using mem_image_of_mem (cellMap j) (hK i)

/-- The cells `F₀F₂(T)` and `F₁F₀(T)` of the solid triangle are disjoint. -/
private theorem disjoint_cells_level_two :
    Disjoint (sierpinskiIFS.wordMap [0, 2] '' convexHull ℝ (range corner))
      (sierpinskiIFS.wordMap [1, 0] '' convexHull ℝ (range corner)) := by
  rw [disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
  -- The second barycentric coordinate is at most `1/4` on the first cell, at least `1/2` on the
  -- second one.
  have h := congrArg (cornerBasis.coord 1) he
  simp only [IFS.wordMap_cons, IFS.wordMap_nil, Function.comp_apply, id_eq, sierpinskiIFS_apply,
    coord_cornerBasis_cellMap] at h
  rw [mem_convexHull_range_corner_iff] at hx hy
  have hs := cornerBasis.sum_coord_apply_eq_one x
  rw [Fin.sum_univ_three] at hs
  norm_num at h
  linarith [hx 0, hx 2, hy 1]

/-- The corner `p₁` of the cell `F₀F₂` is one altitude `(√3/2) (1/2)^2` away from the midpoint of
the side `p₀p₂` of the cell `F₁F₀`. -/
private theorem dist_cells_level_two :
    dist (sierpinskiIFS.wordMap [0, 2] (corner 1))
      (sierpinskiIFS.wordMap [1, 0] (midpoint ℝ (corner 0) (corner 2))) =
      Real.sqrt 3 / 2 * (1 / 2) ^ 2 := by
  have h : (√3 / 2 * (1 / 2) ^ 2 : ℝ) = √(3 / 64) := by
    rw [Real.sqrt_div (by norm_num), show (64 : ℝ) = 8 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    ring
  rw [h, EuclideanSpace.dist_eq]
  congr 1
  simp only [IFS.wordMap_cons, IFS.wordMap_nil, Function.comp_apply, id_eq, sierpinskiIFS_apply,
    cellMap_apply, midpoint_eq_smul_add, invOf_eq_inv, Fin.sum_univ_two, PiLp.smul_apply,
    PiLp.add_apply, corner_apply_zero, corner_apply_one, Real.dist_eq, sq_abs, smul_eq_mul,
    Matrix.cons_val]
  ring_nf
  norm_num

/-- At every level `m ≥ 2` two cells of the solid triangle are disjoint, but contain a vertex and
the midpoint of a side that are one altitude `(√3/2) (1/2)^m` apart. -/
private theorem exists_disjoint_dist_eq (n : ℕ) :
    ∃ w v : List (Fin 3), w.length = n + 2 ∧ v.length = n + 2 ∧
      Disjoint (sierpinskiIFS.wordMap w '' convexHull ℝ (range corner))
        (sierpinskiIFS.wordMap v '' convexHull ℝ (range corner)) ∧
      dist (sierpinskiIFS.wordMap w (corner 1))
        (sierpinskiIFS.wordMap v (midpoint ℝ (corner 0) (corner 2))) =
        Real.sqrt 3 / 2 * (1 / 2) ^ (n + 2) := by
  induction n with
  | zero => exact ⟨[0, 2], [1, 0], rfl, rfl, disjoint_cells_level_two, dist_cells_level_two⟩
  | succ n ih =>
    obtain ⟨w, v, hw, hv, hd, he⟩ := ih
    refine ⟨0 :: w, 0 :: v, by simp [hw], by simp [hv], ?_, ?_⟩
    · simp only [IFS.wordMap_cons, image_comp, sierpinskiIFS_apply]
      exact (disjoint_image_iff (cellMap_injective 0)).2 hd
    · simp only [IFS.wordMap_cons, Function.comp_apply, sierpinskiIFS_apply]
      rw [dist_cellMap, he]
      ring

/-- **The least distance between disjoint cells.** Let `K` be a set in the solid triangle containing
the six vertices of level `1`, such as the gasket or the solid triangle itself. For `m ≥ 2` the
least distance between points of two disjoint cells `F_w(K)`, `F_v(K)` of level `m` is
`(√3/2) (1/2)^m`, the altitude of a cell. -/
theorem isLeast_dist_of_disjoint_wordMap_image {K : Set Plane}
    (hK : (vertices 1 : Set Plane) ⊆ K) (hsub : K ⊆ convexHull ℝ (range corner)) {m : ℕ}
    (hm : 2 ≤ m) :
    IsLeast {d | ∃ w v : List (Fin 3), w.length = m ∧ v.length = m ∧
      Disjoint (sierpinskiIFS.wordMap w '' K) (sierpinskiIFS.wordMap v '' K) ∧
      ∃ x ∈ sierpinskiIFS.wordMap w '' K, ∃ y ∈ sierpinskiIFS.wordMap v '' K, dist x y = d}
      (Real.sqrt 3 / 2 * (1 / 2) ^ m) := by
  have hc (i : Fin 3) : corner i ∈ K := hK (corner_mem_vertices 1 i)
  constructor
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
    obtain ⟨w, v, hw, hv, hd, he⟩ := exists_disjoint_dist_eq n
    have hq : midpoint ℝ (corner 0) (corner 2) ∈ K := by
      rw [← cellMap_apply]
      exact hK (cellMap_mem_vertices_succ 0 (corner_mem_vertices 0 2))
    exact ⟨w, v, hw, hv, hd.mono (image_mono hsub) (image_mono hsub), _,
      mem_image_of_mem _ (hc 1), _, mem_image_of_mem _ hq, he⟩
  · rintro _ ⟨w, v, rfl, hv, hd, x, hx, y, hy, rfl⟩
    exact le_dist_of_disjoint_wordMap_image hc hsub hv.symm hd hx hy

/-- **The least distance between disjoint cells of the gasket.** For `m ≥ 2` the least distance
between points of two disjoint cells of level `m` of the gasket is `(√3/2) (1/2)^m`. -/
theorem isLeast_dist_of_disjoint_wordMap_image_of_isAttractor {K : Set Plane}
    (hK : sierpinskiIFS.IsAttractor K) {m : ℕ} (hm : 2 ≤ m) :
    IsLeast {d | ∃ w v : List (Fin 3), w.length = m ∧ v.length = m ∧
      Disjoint (sierpinskiIFS.wordMap w '' K) (sierpinskiIFS.wordMap v '' K) ∧
      ∃ x ∈ sierpinskiIFS.wordMap w '' K, ∃ y ∈ sierpinskiIFS.wordMap v '' K, dist x y = d}
      (Real.sqrt 3 / 2 * (1 / 2) ^ m) :=
  isLeast_dist_of_disjoint_wordMap_image
    ((vertices_subset_vertexSet 1).trans (vertexSet_subset_of_isAttractor hK))
    (subset_convexHull_of_isAttractor hK) hm

/-! ### The solid triangle is not the gasket -/

/-- The barycentric coordinates of the centroid of the triangle are `1/3`. -/
private theorem coord_cornerBasis_centroid (i : Fin 3) :
    cornerBasis.coord i (Finset.univ.centroid ℝ corner) = 1 / 3 := by
  simpa using cornerBasis.coord_apply_centroid (Finset.mem_univ i)

/-- The open triangle whose corners are the side midpoints `qᵢ = midpoint(pᵢ₊₁, pᵢ₊₂)` is the set
of points whose barycentric coordinates are all less than `1/2`. -/
theorem interior_convexHull_range_midpoint :
    interior (convexHull ℝ (range fun i : Fin 3 ↦ midpoint ℝ (corner (i + 1)) (corner (i + 2)))) =
      {x | ∀ i, cornerBasis.coord i x < 1 / 2} := by
  -- The homothety `e` of ratio `-1/2` about the centroid takes `pᵢ` to `qᵢ`.
  let e : Plane ≃ᵃ[ℝ] Plane :=
    AffineEquiv.homothetyUnitsMulHom (Finset.univ.centroid ℝ corner)
      (Units.mk0 (-1 / 2 : ℝ) (by norm_num))
  have he (i : Fin 3) (x : Plane) :
      cornerBasis.coord i (e x) = (1 - cornerBasis.coord i x) / 2 := by
    rw [AffineEquiv.coe_homothetyUnitsMulHom_apply, Units.val_mk0, ← coe_cornerBasis,
      cornerBasis.coord_homothety_centroid, Fintype.card_fin]
    ring
  have hq : (range fun i : Fin 3 ↦ midpoint ℝ (corner (i + 1)) (corner (i + 2))) =
      e '' range corner := by
    rw [← range_comp]
    congr 1
    ext1 i
    refine cornerBasis.ext_elem fun j ↦ ?_
    rw [Function.comp_apply, he, AffineMap.map_midpoint, midpoint_eq_smul_add]
    simp only [coord_cornerBasis_corner, invOf_eq_inv, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> norm_num
  have himage : interior (e '' convexHull ℝ (range corner)) =
      e '' interior (convexHull ℝ (range corner)) :=
    (e.toContinuousAffineEquiv.toHomeomorph.image_interior _).symm
  rw [hq, ← AffineEquiv.coe_toAffineMap, ← AffineMap.image_convexHull, AffineEquiv.coe_toAffineMap,
    himage, ← coe_cornerBasis, cornerBasis.interior_convexHull]
  ext x
  obtain ⟨y, rfl⟩ := e.surjective x
  rw [e.injective.mem_set_image, mem_ofPred_eq, mem_ofPred_eq]
  refine forall_congr' fun i ↦ ?_
  rw [he]
  constructor <;> intro h <;> linarith

/-- **The three cells of the solid triangle leave out the open middle triangle.** The union of the
images of the solid triangle `T` under the three cell maps is `T` without the open triangle whose
corners are the midpoints of the sides. -/
theorem iUnion_cellMap_image_convexHull :
    ⋃ i, cellMap i '' convexHull ℝ (range corner) = convexHull ℝ (range corner) \
      interior (convexHull ℝ
        (range fun i : Fin 3 ↦ midpoint ℝ (corner (i + 1)) (corner (i + 2)))) := by
  rw [interior_convexHull_range_midpoint]
  ext x
  simp only [cellMap_image_convexHull, mem_iUnion, mem_ofPred_eq, mem_sdiff, not_forall, not_lt,
    exists_and_left]

/-- **The solid triangle is not an attractor of the Sierpiński system.** -/
theorem not_isAttractor_convexHull :
    ¬sierpinskiIFS.IsAttractor (convexHull ℝ (range corner)) := by
  intro h
  -- The centroid lies in the triangle, but its coordinates `1/3` are less than `1/2`.
  have hmem : Finset.univ.centroid ℝ corner ∈ convexHull ℝ (range corner) :=
    mem_convexHull_range_corner_iff.2 fun _ ↦ by
      rw [coord_cornerBasis_centroid]; norm_num
  rw [← h.iUnion_image_eq] at hmem
  simp only [sierpinskiIFS_apply, cellMap_image_convexHull, mem_iUnion, mem_ofPred_eq,
    coord_cornerBasis_centroid] at hmem
  obtain ⟨_, -, hi⟩ := hmem
  norm_num at hi

/-- **The vertices are not dense in the solid triangle.** The closure of the vertex set `V_*` is a
proper subset of the solid triangle. -/
theorem closure_vertexSet_ssubset_convexHull :
    closure vertexSet ⊂ convexHull ℝ (range corner) := by
  have hK := sierpinskiIFS.isAttractor_attractor
  rw [closure_vertexSet hK]
  refine (subset_convexHull_of_isAttractor hK).ssubset_of_ne fun h ↦ ?_
  exact not_isAttractor_convexHull (h ▸ hK)

end TauCeti.Examples.SierpinskiGasketCells
