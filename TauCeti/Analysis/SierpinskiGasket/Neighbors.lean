/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SierpinskiGasket.CellSeparation
public import TauCeti.Analysis.SierpinskiGasket.LevelGraph
public import TauCeti.Analysis.SierpinskiGasket.Network
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import TauCeti.Analysis.SierpinskiGasket.EdgeDecomposition
import TauCeti.Analysis.SierpinskiGasket.Renormalisation

/-!
# Neighbours in the level graphs of the Sierpiński gasket

`neighbors m x` is the finite set of points `y` such that `{x, y}` is an edge of level `m`. The
neighbours of level `m + 1` are images of neighbours of level `m` under the cell maps, and since
two first-level copies of the solid triangle meet only at their common junction point
(`cellMap_eq_cellMap_iff`), only the copy containing a point contributes to its neighbours,
unless the point is a junction:

* a corner `pᵢ` lies in one copy only, so `neighbors (m + 1) pᵢ` is the image under `Fᵢ` of
  `neighbors m pᵢ` (`neighbors_succ_corner`); hence the two neighbours of `pᵢ` at level `m` are
  the images of the other two corners under the constant word `i⋯i` (`neighbors_corner`);
* a point `Fᵢ x` with `x` not a corner `pⱼ`, `j ≠ i`, lies in the copy `i` only
  (`neighbors_succ_cellMap`);
* a junction point `Fᵢ pₖ = Fₖ pᵢ`, `i ≠ k`, has the neighbours of `pₖ` moved by `Fᵢ` and those
  of `pᵢ` moved by `Fₖ`, two disjoint sets (`neighbors_succ_cellMap_corner`).

By induction every corner has two neighbours (`card_neighbors_corner`) and every other vertex has
four (`card_neighbors_of_notMem_vertices_zero`); in the language of `levelGraph`, these are the
degrees (`degree_levelGraph_corner`, `degree_levelGraph_of_notMem_vertices_zero`), and
`map_neighborFinset_levelGraph` identifies the neighbour finsets themselves. Counting the edges
at each vertex then gives the number of vertices, `|V_m| = (3^(m+1) + 3) / 2` (`card_vertices`),
from the edge count `3^(m+1)`, and the total weight `6 · 5^m` of the level network
(`totalWeight_levelNetwork`). In each cell with a corner at `x` two sides end at `x`, so a
non-corner vertex is a corner of exactly two cells and a corner of exactly one
(`card_filter_wordMap_corner_eq_of_notMem_vertices_zero`, `card_filter_wordMap_corner_eq_corner`),
which turns sums over the corners of all the cells into sums over the vertices
(`sum_wordMap_corner`). A sum over the neighbours of a vertex is a sum over the cells with a corner
there, at the same level (`sum_neighbors_eq_sum_wordMap`) and at the next one
(`sum_neighbors_succ_eq_sum_wordMap_midpoint`). The explicit neighbours of the corners are the
points entering the normal derivatives at the boundary, and the degrees are the diagonal of the
level graph Laplacians; `levelNetwork_laplacian_mulVec_eq_sum_neighbors` writes the Laplacian of a
level network as a sum over neighbours, and `levelNetwork_weight` the weight of a vertex as a
multiple of the number of its neighbours.

The neighbours at level `m + 1` of a new vertex, the midpoint of a side of a cell of level `m`, are
the two ends of that side and the midpoints of the two other sides of the cell
(`neighbors_succ_wordMap_midpoint`). So a new vertex has two old neighbours
(`card_filter_neighbors_succ_mem_vertices`), while the neighbours of an old vertex are all new
(`disjoint_neighbors_succ_vertices`).

## References

* J. Kigami, *Harmonic calculus on p.c.f. self-similar sets*, Trans. Amer. Math. Soc. 335
  (1993), 721–755, Example 8.2.
* R. S. Strichartz, *Analysis on fractals*, Notices Amer. Math. Soc. 46 (1999), 1199–1208.
-/

public section

noncomputable section

open Set
open scoped Matrix

namespace TauCeti.SierpinskiGasket

open Classical in
/-- The neighbours of `x` in the level-`m` graph: the vertices `y` such that `{x, y}` is an edge
of level `m`. -/
def neighbors (m : ℕ) (x : Plane) : Finset Plane :=
  (vertices m).filter fun y ↦ s(x, y) ∈ edges m

@[simp]
theorem mem_neighbors {m : ℕ} {x y : Plane} : y ∈ neighbors m x ↔ s(x, y) ∈ edges m := by
  classical
  simp only [neighbors, Finset.mem_filter, and_iff_right_iff_imp]
  exact fun h ↦ mem_vertices_of_mem_edges h (Sym2.mem_mk_right x y)

/-- Adjacency in the level graphs is symmetric. -/
theorem mem_neighbors_comm {m : ℕ} {x y : Plane} : y ∈ neighbors m x ↔ x ∈ neighbors m y := by
  rw [mem_neighbors, mem_neighbors, Sym2.eq_swap]

/-- No point is its own neighbour. -/
theorem notMem_neighbors_self (m : ℕ) (x : Plane) : x ∉ neighbors m x := by
  simp

/-- A point with a neighbour is a vertex of the same level. -/
theorem mem_vertices_of_mem_neighbors {m : ℕ} {x y : Plane} (h : y ∈ neighbors m x) :
    x ∈ vertices m :=
  mem_vertices_of_mem_edges (mem_neighbors.1 h) (Sym2.mem_mk_left x y)

/-- Every vertex lies in the solid triangle. -/
theorem mem_convexHull_of_mem_vertices {m : ℕ} {x : Plane} (hx : x ∈ vertices m) :
    x ∈ convexHull ℝ (range corner) := by
  obtain ⟨w, i, rfl⟩ := mem_vertices.1 hx
  exact mapsTo_wordMap_convexHull _ (subset_convexHull ℝ _ (mem_range_self i))

/-- The neighbours at level `0` of a corner are the two other corners. -/
theorem neighbors_zero_corner (i : Fin 3) :
    neighbors 0 (corner i) = {corner (i + 1), corner (i + 2)} := by
  ext y
  simp only [mem_neighbors, mem_edges_zero, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨j, h⟩
    rcases Sym2.eq_iff.1 h with ⟨hj, rfl⟩ | ⟨rfl, hj⟩
    · obtain rfl := corner_injective hj
      exact Or.inl rfl
    · obtain rfl := corner_injective hj
      refine Or.inr ?_
      fin_cases j <;> rfl
  · rintro (rfl | rfl)
    · exact ⟨i, rfl⟩
    · refine ⟨i + 2, Sym2.eq_swap.trans ?_⟩
      fin_cases i <;> rfl

/-- `y` is a neighbour of `x` at level `m + 1` iff, for some cell map `Fᵢ`, `x = Fᵢ a` and
`y = Fᵢ b` with `b` a neighbour of `a` at level `m`; the index `i` may depend on `y`, since at a
junction point the edges come from two cell maps. -/
theorem mem_neighbors_succ {m : ℕ} {x y : Plane} :
    y ∈ neighbors (m + 1) x ↔
      ∃ i a b, b ∈ neighbors m a ∧ cellMap i a = x ∧ cellMap i b = y := by
  simp only [mem_neighbors, mem_edges_succ]
  constructor
  · rintro ⟨i, e, he, hxy⟩
    induction e using Sym2.ind with
    | _ a b =>
    rw [Sym2.map_mk, Sym2.eq_iff] at hxy
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨i, a, b, he, rfl, rfl⟩
    · exact ⟨i, b, a, by rwa [Sym2.eq_swap], rfl, rfl⟩
  · rintro ⟨i, a, b, h, rfl, rfl⟩
    exact ⟨i, s(a, b), h, rfl⟩

/-- **The neighbours of an image point.** A neighbour of level `m + 1` of `Fᵢ a`, for a point `a`
of the solid triangle, is the image under `Fᵢ` of a neighbour of `a` of level `m`, unless `a` is
a corner `pⱼ`, `j ≠ i`; then it may also be the image under `Fⱼ` of a neighbour of `pᵢ`, since
`Fᵢ pⱼ = Fⱼ pᵢ`. -/
theorem mem_neighbors_succ_cellMap {m : ℕ} {i : Fin 3} {a y : Plane}
    (ha : a ∈ convexHull ℝ (range corner)) :
    y ∈ neighbors (m + 1) (cellMap i a) ↔
      (∃ b ∈ neighbors m a, cellMap i b = y) ∨
        ∃ j, j ≠ i ∧ a = corner j ∧ ∃ b ∈ neighbors m (corner i), cellMap j b = y := by
  rw [mem_neighbors_succ]
  constructor
  · rintro ⟨j, a', b, hb, ha', rfl⟩
    have ha'T := mem_convexHull_of_mem_vertices (mem_vertices_of_mem_neighbors hb)
    rcases eq_or_ne j i with rfl | hji
    · obtain rfl := cellMap_injective j ha'
      exact Or.inl ⟨b, hb, rfl⟩
    · obtain ⟨rfl, rfl⟩ := (cellMap_eq_cellMap_iff hji ha'T ha).1 ha'
      exact Or.inr ⟨j, hji, rfl, b, hb, rfl⟩
  · rintro (⟨b, hb, rfl⟩ | ⟨j, -, rfl, b, hb, rfl⟩)
    · exact ⟨i, a, b, hb, rfl, rfl⟩
    · exact ⟨j, corner i, b, hb, cellMap_corner_comm j i, rfl⟩

/-- A point `Fᵢ a`, with `a` in the solid triangle but not a corner `pⱼ` with `j ≠ i`, lies in
the first-level copy `Fᵢ` only, so its neighbours of level `m + 1` are the images under `Fᵢ` of
those of `a` of level `m`. -/
theorem neighbors_succ_cellMap {m : ℕ} (i : Fin 3) {a : Plane}
    (ha : a ∈ convexHull ℝ (range corner)) (ha' : ∀ j, j ≠ i → a ≠ corner j) :
    neighbors (m + 1) (cellMap i a) = (neighbors m a).image (cellMap i) := by
  classical
  ext y
  rw [mem_neighbors_succ_cellMap ha, Finset.mem_image]
  refine or_iff_left ?_
  rintro ⟨j, hji, rfl, -⟩
  exact ha' j hji rfl

/-- A corner `pᵢ` lies in the single first-level copy `Fᵢ`, so its neighbours of level `m + 1`
are the images under `Fᵢ` of its neighbours of level `m`. -/
theorem neighbors_succ_corner (m : ℕ) (i : Fin 3) :
    neighbors (m + 1) (corner i) = (neighbors m (corner i)).image (cellMap i) := by
  have h := neighbors_succ_cellMap (m := m) i (subset_convexHull ℝ _ (mem_range_self i))
    fun j hji hij ↦ hji (corner_injective hij).symm
  rwa [(isFixedPt_cellMap i).eq] at h

/-- The neighbours of a corner `pᵢ` at level `m` are the images of the two other corners under
the constant word `i⋯i` of length `m`. -/
theorem neighbors_corner (m : ℕ) (i : Fin 3) :
    neighbors m (corner i) =
      {sierpinskiIFS.wordMap (List.replicate m i) (corner (i + 1)),
        sierpinskiIFS.wordMap (List.replicate m i) (corner (i + 2))} := by
  classical
  induction m with
  | zero => simpa using neighbors_zero_corner i
  | succ m ih =>
    rw [neighbors_succ_corner, ih, Finset.image_insert, Finset.image_singleton]
    simp [List.replicate_succ, IFS.wordMap_cons]

/-- Every corner has exactly two neighbours at each level. -/
@[simp]
theorem card_neighbors_corner (m : ℕ) (i : Fin 3) : (neighbors m (corner i)).card = 2 := by
  classical
  induction m with
  | zero =>
    rw [neighbors_zero_corner, Finset.card_pair]
    intro h
    have := corner_injective h
    fin_cases i <;> simp_all
  | succ m ih =>
    rw [neighbors_succ_corner, Finset.card_image_of_injective _ (cellMap_injective i), ih]

/-- The point `Fᵢ pₖ = Fₖ pᵢ`, a junction point when `i ≠ k`, has the neighbours of `pₖ` moved by
`Fᵢ` and the neighbours of `pᵢ` moved by `Fₖ`. When `i = k` the two halves coincide. -/
theorem neighbors_succ_cellMap_corner (m : ℕ) (i k : Fin 3) :
    neighbors (m + 1) (cellMap i (corner k)) =
      (neighbors m (corner k)).image (cellMap i) ∪ (neighbors m (corner i)).image (cellMap k) := by
  classical
  ext y
  rw [mem_neighbors_succ_cellMap (subset_convexHull ℝ _ (mem_range_self k)), Finset.mem_union,
    Finset.mem_image, Finset.mem_image]
  constructor
  · rintro (h | ⟨j, -, hkj, h⟩)
    · exact Or.inl h
    · obtain rfl := corner_injective hkj
      exact Or.inr h
  · rintro (h | h)
    · exact Or.inl h
    · rcases eq_or_ne k i with rfl | hki
      · exact Or.inl h
      · exact Or.inr ⟨k, hki, rfl, h⟩

/-- The two halves of the neighbourhood of a junction point are disjoint. -/
theorem disjoint_image_neighbors_corner (m : ℕ) {i k : Fin 3} (hik : i ≠ k) :
    Disjoint ((neighbors m (corner k)).image (cellMap i))
      ((neighbors m (corner i)).image (cellMap k)) := by
  classical
  rw [Finset.disjoint_left]
  rintro y hy hy'
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
  obtain ⟨c, hc, hcb⟩ := Finset.mem_image.1 hy'
  have hbT := mem_convexHull_of_mem_vertices (mem_vertices_of_mem_neighbors
    (mem_neighbors_comm.1 hb))
  have hcT := mem_convexHull_of_mem_vertices (mem_vertices_of_mem_neighbors
    (mem_neighbors_comm.1 hc))
  obtain ⟨rfl, -⟩ := (cellMap_eq_cellMap_iff hik hbT hcT).1 hcb.symm
  exact notMem_neighbors_self m _ hb

/-- Every vertex of level `m` other than the three corners has exactly four neighbours. -/
theorem card_neighbors_of_notMem_vertices_zero {m : ℕ} {x : Plane} (hx : x ∈ vertices m)
    (hx₀ : x ∉ vertices 0) : (neighbors m x).card = 4 := by
  classical
  induction m generalizing x with
  | zero => exact absurd hx hx₀
  | succ m ih =>
    obtain ⟨i, a, ha, rfl⟩ := mem_vertices_succ.1 hx
    have haT := mem_convexHull_of_mem_vertices ha
    by_cases ha₀ : a ∈ vertices 0
    · obtain ⟨k, rfl⟩ := mem_vertices_zero.1 ha₀
      have hik : i ≠ k := by
        rintro rfl
        exact hx₀ (by simp)
      rw [neighbors_succ_cellMap_corner m i k,
        Finset.card_union_of_disjoint (disjoint_image_neighbors_corner m hik),
        Finset.card_image_of_injective _ (cellMap_injective i),
        Finset.card_image_of_injective _ (cellMap_injective k), card_neighbors_corner,
        card_neighbors_corner]
    · rw [neighbors_succ_cellMap i haT fun j _ hj ↦ ha₀ (by simp [hj]),
        Finset.card_image_of_injective _ (cellMap_injective i), ih ha ha₀]

/-- Every vertex has at least two neighbours. -/
theorem two_le_card_neighbors {m : ℕ} {x : Plane} (hx : x ∈ vertices m) :
    2 ≤ (neighbors m x).card := by
  by_cases hx₀ : x ∈ vertices 0
  · obtain ⟨i, rfl⟩ := mem_vertices_zero.1 hx₀
    rw [card_neighbors_corner]
  · simp [card_neighbors_of_notMem_vertices_zero hx hx₀]

/-- Every vertex of level `m` has a neighbour at that level. -/
theorem card_neighbors_pos {m : ℕ} {x : Plane} (hx : x ∈ vertices m) :
    0 < (neighbors m x).card :=
  two_pos.trans_le (two_le_card_neighbors hx)

/-! ### Sums over neighbours -/

/-- A sum over the neighbours of `x` in the level graph, as a sum over the finite set
`neighbors m x` of points of the plane. -/
theorem sum_filter_mem_edges_eq_sum_neighbors {M : Type*} [AddCommMonoid M] {m : ℕ} (x : Plane)
    (f : Plane → M) :
    ∑ y : ↥(vertices m) with s(x, y.val) ∈ edges m, f y = ∑ y ∈ neighbors m x, f y := by
  classical
  refine Finset.sum_bij (fun y _ ↦ y.val) (fun y hy ↦ ?_) (fun _ _ _ _ ↦ Subtype.ext)
    (fun y hy ↦ ?_) fun _ _ ↦ rfl
  · simpa using hy
  · have h := mem_neighbors.1 hy
    exact ⟨⟨y, mem_vertices_of_mem_edges h (Sym2.mem_mk_right _ _)⟩, by simpa using h, rfl⟩

/-- The Laplacian of the level network at a vertex `x` is `(5/3)^m` times the sum of the
differences `f x - f y` over the points `y` of `neighbors m x`. -/
theorem levelNetwork_laplacian_mulVec_eq_sum_neighbors {m : ℕ} (f : Plane → ℝ) {x : Plane}
    (hx : x ∈ vertices m) :
    ((levelNetwork m).laplacian *ᵥ fun y ↦ f y) ⟨x, hx⟩ =
      (5 / 3) ^ m * ∑ y ∈ neighbors m x, (f x - f y) := by
  classical
  rw [levelNetwork_laplacian_mulVec_apply,
    sum_filter_mem_edges_eq_sum_neighbors x fun y ↦ f x - f y]

/-- The weight of a vertex in the level network, its total conductance, is `(5/3)^m` times its
number of neighbours. -/
@[simp]
theorem levelNetwork_weight {m : ℕ} (x : ↥(vertices m)) :
    (levelNetwork m).weight x = (5 / 3) ^ m * (neighbors m x).card := by
  classical
  rw [ElectricalNetwork.weight_eq_sum]
  simp only [levelNetwork_cond]
  rw [← Finset.sum_filter,
    sum_filter_mem_edges_eq_sum_neighbors (x : Plane) fun _ ↦ (5 / 3 : ℝ) ^ m, Finset.sum_const,
    nsmul_eq_mul, mul_comm]

/-! ### Old and new vertices -/

/-- Two different corners of a cell of level `|w|` are neighbours at that level. -/
theorem wordMap_corner_mem_neighbors (w : List (Fin 3)) {i j : Fin 3} (hij : i ≠ j) :
    sierpinskiIFS.wordMap w (corner j) ∈
      neighbors w.length (sierpinskiIFS.wordMap w (corner i)) := by
  obtain rfl | rfl : j = i + 1 ∨ i = j + 1 := by
    revert i j
    decide
  · exact mem_neighbors.2 (mk_wordMap_corner_mem_edges w i)
  · exact mem_neighbors_comm.1 (mem_neighbors.2 (mk_wordMap_corner_mem_edges w j))

/-- **The neighbours of a new vertex.** At level `m + 1`, the neighbours of the image `F_w(qᵢ)` of
the midpoint `qᵢ` of the side opposite `pᵢ`, under a word `w` of length `m`, are the images of the
ends `pᵢ₊₁` and `pᵢ₊₂` of that side and of the midpoints `qᵢ₊₁` and `qᵢ₊₂` of the two other
sides. -/
theorem neighbors_succ_wordMap_midpoint {m : ℕ} (w : Fin m → Fin 3) (i : Fin 3) :
    neighbors (m + 1) (sierpinskiIFS.wordMap (List.ofFn w)
        (midpoint ℝ (corner (i + 1)) (corner (i + 2)))) =
      {sierpinskiIFS.wordMap (List.ofFn w) (corner (i + 1)),
        sierpinskiIFS.wordMap (List.ofFn w) (corner (i + 2)),
        sierpinskiIFS.wordMap (List.ofFn w) (midpoint ℝ (corner (i + 2)) (corner i)),
        sierpinskiIFS.wordMap (List.ofFn w) (midpoint ℝ (corner i) (corner (i + 1)))} := by
  classical
  have e : i + 1 + 1 = i + 2 ∧ i + 1 + 2 = i ∧ i + 2 + 1 = i ∧ i + 2 + 2 = i + 1 := by
    revert i
    decide
  have ne : i + 1 ≠ i ∧ i + 2 ≠ i ∧ i + 1 ≠ i + 2 := by
    revert i
    decide
  have hV (j : Fin 3) := mem_vertices.2 ⟨w, j, rfl⟩
  -- `F_w (Fₐ pⱼ)` is a neighbour of `F_w (Fₐ pₖ)`, for each of the two subcells `a` through `qᵢ`.
  have key (a : Fin 3) {j k : Fin 3} (h : j ≠ k) :=
    wordMap_corner_mem_neighbors (List.ofFn w ++ [a]) h
  simp only [IFS.wordMap_append, IFS.wordMap_cons, IFS.wordMap_nil, Function.comp_apply, id_eq,
    sierpinskiIFS_apply, cellMap_apply, List.length_append, List.length_ofFn,
    List.length_singleton] at key
  have h₁ := key (i + 1) ne.2.2.symm
  have h₂ := key (i + 2) ne.2.2
  have h₃ := key (i + 2) ne.1
  have h₄ := key (i + 1) ne.2.1
  rw [midpoint_self] at h₁ h₂
  rw [midpoint_comm (corner (i + 2)) (corner (i + 1))] at h₂ h₃
  rw [midpoint_comm (corner (i + 1)) (corner i)] at h₄
  refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
  · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨h₁, h₂, h₃, h₄⟩
  · have hq₁ := wordMap_midpoint_notMem_vertices w (i + 1)
    have hq₂ := wordMap_midpoint_notMem_vertices w (i + 2)
    have hq := (wordMap_midpoint_injective m).ne
      (a₁ := (w, i + 1)) (a₂ := (w, i + 2)) (by simp)
    simp only [e.1, e.2.1, e.2.2.1, e.2.2.2] at hq₁ hq₂ hq
    rw [card_neighbors_of_notMem_vertices_zero (wordMap_midpoint_mem_vertices_succ w i)
      fun h ↦ wordMap_midpoint_notMem_vertices w i (monotone_vertices (Nat.zero_le m) h),
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hq]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h ↦ hq₁ (h ▸ hV _), fun h ↦ hq₂ (h ▸ hV _)⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h ↦ ne.2.2 (corner_injective (wordMap_injective _ h)),
        fun h ↦ hq₁ (h ▸ hV _), fun h ↦ hq₂ (h ▸ hV _)⟩

/-- A sum over the neighbours of a new vertex has four terms: the points listed in
`neighbors_succ_wordMap_midpoint` are different. -/
theorem sum_neighbors_succ_wordMap_midpoint {M : Type*} [AddCommMonoid M] {m : ℕ}
    (w : Fin m → Fin 3) (i : Fin 3) (g : Plane → M) :
    ∑ y ∈ neighbors (m + 1) (sierpinskiIFS.wordMap (List.ofFn w)
        (midpoint ℝ (corner (i + 1)) (corner (i + 2)))), g y =
      g (sierpinskiIFS.wordMap (List.ofFn w) (corner (i + 1))) +
        (g (sierpinskiIFS.wordMap (List.ofFn w) (corner (i + 2))) +
        (g (sierpinskiIFS.wordMap (List.ofFn w) (midpoint ℝ (corner (i + 2)) (corner i))) +
        g (sierpinskiIFS.wordMap (List.ofFn w) (midpoint ℝ (corner i) (corner (i + 1)))))) := by
  classical
  -- The set of the four points has four elements, so no point is repeated.
  have hcard := card_neighbors_of_notMem_vertices_zero (wordMap_midpoint_mem_vertices_succ w i)
    fun h ↦ wordMap_midpoint_notMem_vertices w i (monotone_vertices (Nat.zero_le m) h)
  rw [neighbors_succ_wordMap_midpoint] at hcard ⊢
  rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_pair]
  · intro h
    rw [h, Finset.pair_eq_singleton] at hcard
    exact absurd (hcard.symm.trans_le Finset.card_le_three) (by norm_num)
  · intro h
    rw [Finset.insert_eq_of_mem h] at hcard
    exact absurd (hcard.symm.trans_le Finset.card_le_three) (by norm_num)
  · intro h
    rw [Finset.insert_eq_of_mem h] at hcard
    exact absurd (hcard.symm.trans_le Finset.card_le_three) (by norm_num)

/-- A corner `pⱼ` of the subcell `a ≠ j` of a cell of level `m` is the midpoint of a side of that
cell, so it is not a vertex of level `m`. -/
private theorem wordMap_append_singleton_corner_notMem_vertices {m : ℕ} (w : Fin m → Fin 3)
    {a j : Fin 3} (haj : a ≠ j) :
    sierpinskiIFS.wordMap (List.ofFn w ++ [a]) (corner j) ∉ vertices m := by
  obtain ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ :
      ∃ i, (a = i + 1 ∧ j = i + 2) ∨ (a = i + 2 ∧ j = i + 1) := by
    revert a j
    decide
  · simpa [IFS.wordMap_append, IFS.wordMap_cons, IFS.wordMap_nil] using
      wordMap_midpoint_notMem_vertices w i
  · simpa [IFS.wordMap_append, IFS.wordMap_cons, IFS.wordMap_nil,
      midpoint_comm (corner (i + 2)) (corner (i + 1))] using wordMap_midpoint_notMem_vertices w i

/-- No two vertices of level `m` are neighbours at level `m + 1`: every edge of level `m + 1` has
the midpoint of a side of a cell of level `m` as an end. -/
theorem disjoint_neighbors_succ_vertices {m : ℕ} {x : Plane} (hx : x ∈ vertices m) :
    Disjoint (neighbors (m + 1) x) (vertices m) := by
  rw [Finset.disjoint_left]
  intro y hy hy'
  obtain ⟨w, j, h⟩ := mem_edges.1 (mem_neighbors.1 hy)
  have hends (z : Plane) (hz : z ∈ s(x, y)) : z ∈ vertices m := by
    obtain rfl | rfl := Sym2.mem_iff.1 hz
    exacts [hx, hy']
  have hj := hends _ (h ▸ Sym2.mem_mk_left _ _)
  have hj' := hends _ (h ▸ Sym2.mem_mk_right _ _)
  rw [List.ofFn_succ', List.concat_eq_append] at hj hj'
  by_cases ha : w (Fin.last m) = j
  · exact wordMap_append_singleton_corner_notMem_vertices _ (by simp [ha]) hj'
  · exact wordMap_append_singleton_corner_notMem_vertices _ ha hj

/-- The number of neighbours of a vertex is the same at its level and at the next. -/
theorem card_neighbors_succ {m : ℕ} {x : Plane} (hx : x ∈ vertices m) :
    (neighbors (m + 1) x).card = (neighbors m x).card := by
  by_cases hx₀ : x ∈ vertices 0
  · obtain ⟨i, rfl⟩ := mem_vertices_zero.1 hx₀
    rw [card_neighbors_corner, card_neighbors_corner]
  · rw [card_neighbors_of_notMem_vertices_zero hx hx₀,
      card_neighbors_of_notMem_vertices_zero (vertices_subset_vertices_succ m hx) hx₀]

open Classical in
/-- **A new vertex has two old neighbours.** A vertex of level `m + 1` outside `V_m` has exactly two
neighbours in `V_m`, the ends of the side of which it is the midpoint. -/
theorem card_filter_neighbors_succ_mem_vertices {m : ℕ} {x : Plane} (hx : x ∈ vertices (m + 1))
    (hx' : x ∉ vertices m) : ((neighbors (m + 1) x).filter (· ∈ vertices m)).card = 2 := by
  obtain h | ⟨w, i, rfl⟩ := mem_vertices_succ_iff_mem_or_exists_midpoint.1 hx
  · exact absurd h hx'
  have e : i + 1 + 1 = i + 2 ∧ i + 1 + 2 = i ∧ i + 2 + 1 = i ∧ i + 2 + 2 = i + 1 := by
    clear * -
    revert i
    decide
  have hV (j : Fin 3) := mem_vertices.2 ⟨w, j, rfl⟩
  have hq₁ := wordMap_midpoint_notMem_vertices w (i + 1)
  have hq₂ := wordMap_midpoint_notMem_vertices w (i + 2)
  rw [e.1, e.2.1] at hq₁
  rw [e.2.2.1, e.2.2.2] at hq₂
  rw [neighbors_succ_wordMap_midpoint]
  simp only [Finset.filter_insert, Finset.filter_singleton, hV, hq₁, hq₂, ite_true, ite_false]
  refine Finset.card_pair fun h ↦ ?_
  simpa using corner_injective (wordMap_injective _ h)

/-! ### Degrees in the level graphs and the number of vertices -/

/-- The neighbour finset of a vertex in the level graph, seen in the plane, is its set of
neighbours. -/
theorem map_neighborFinset_levelGraph {m : ℕ} (x : ↥(vertices m))
    [Fintype ((levelGraph m).neighborSet x)] :
    ((levelGraph m).neighborFinset x).map (Function.Embedding.subtype (· ∈ vertices m)) =
      neighbors m x := by
  ext y
  simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, levelGraph_adj,
    Function.Embedding.coe_subtype, mem_neighbors]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · intro hy
    exact ⟨⟨y, mem_vertices_of_mem_edges hy (Sym2.mem_mk_right _ _)⟩, hy, rfl⟩

/-- The degree of a vertex in the level graph is its number of neighbours. -/
theorem degree_levelGraph {m : ℕ} (x : ↥(vertices m))
    [Fintype ((levelGraph m).neighborSet x)] :
    (levelGraph m).degree x = (neighbors m x).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← map_neighborFinset_levelGraph,
    Finset.card_map]

/-- Each corner has degree `2` in every level graph. -/
@[simp]
theorem degree_levelGraph_corner (m : ℕ) (i : Fin 3)
    [Fintype ((levelGraph m).neighborSet ⟨corner i, corner_mem_vertices m i⟩)] :
    (levelGraph m).degree ⟨corner i, corner_mem_vertices m i⟩ = 2 := by
  rw [degree_levelGraph, card_neighbors_corner]

/-- Every vertex outside `V₀` has degree `4` in its level graph. -/
theorem degree_levelGraph_of_notMem_vertices_zero {m : ℕ} (x : ↥(vertices m))
    [Fintype ((levelGraph m).neighborSet x)] (hx : x.val ∉ vertices 0) :
    (levelGraph m).degree x = 4 := by
  rw [degree_levelGraph, card_neighbors_of_notMem_vertices_zero x.property hx]

/-- The handshake identity of the level graphs: summing the numbers of neighbours over the
vertices counts every edge twice. -/
theorem sum_card_neighbors (m : ℕ) :
    ∑ x ∈ vertices m, (neighbors m x).card = 2 * (edges m).card := by
  classical
  rw [← map_edgeFinset_levelGraph, Finset.card_map,
    ← SimpleGraph.sum_degrees_eq_twice_card_edges, ← Finset.sum_coe_sort]
  exact Finset.sum_congr rfl fun x _ ↦ (degree_levelGraph x).symm

/-- **The total weight of the level networks** is `6 · 5^m`: each of the `3^(m+1)` edges has
conductance `(5/3)^m` and is counted from both its ends. -/
@[simp]
theorem totalWeight_levelNetwork (m : ℕ) : (levelNetwork m).totalWeight = 6 * 5 ^ m := by
  classical
  have hN : levelNetwork m = (levelGraph m).unitNetwork.reweight fun _ ↦ (5 / 3) ^ m := by
    ext x y
    simp
  have hcard : (levelGraph m).edgeFinset.card = 3 ^ (m + 1) := by
    rw [← card_edges, ← map_edgeFinset_levelGraph, Finset.card_map]
  rw [hN, ElectricalNetwork.totalWeight_reweight_const, SimpleGraph.totalWeight_unitNetwork, hcard]
  push_cast
  rw [div_pow]
  field_simp
  ring

/-- The vertex count in a form free of division: `2 |V_m| = 3^(m+1) + 3`. -/
theorem two_mul_card_vertices (m : ℕ) : 2 * (vertices m).card = 3 ^ (m + 1) + 3 := by
  classical
  have hsub : vertices 0 ⊆ vertices m := monotone_vertices (Nat.zero_le m)
  have hout : ∑ x ∈ vertices m \ vertices 0, (neighbors m x).card =
      ((vertices m).card - 3) * 4 := by
    rw [Finset.sum_const_nat fun x hx ↦
      card_neighbors_of_notMem_vertices_zero (Finset.mem_sdiff.1 hx).1 (Finset.mem_sdiff.1 hx).2,
      Finset.card_sdiff_of_subset hsub, card_vertices_zero]
  have hcorner : ∑ x ∈ vertices 0, (neighbors m x).card = 3 * 2 := by
    rw [Finset.sum_const_nat (m := 2) fun x hx ↦ ?_, card_vertices_zero]
    obtain ⟨i, rfl⟩ := mem_vertices_zero.1 hx
    exact card_neighbors_corner m i
  have hsum := sum_card_neighbors m
  rw [← Finset.sum_sdiff hsub, hout, hcorner, card_edges] at hsum
  have h3 : 3 ≤ (vertices m).card := card_vertices_zero ▸ Finset.card_le_card hsub
  rw [pow_succ] at hsum ⊢
  omega

/-- **The number of vertices.** The level-`m` graph has `(3^(m+1) + 3) / 2` vertices: `3, 6, 15,
42, …`. -/
theorem card_vertices (m : ℕ) : (vertices m).card = (3 ^ (m + 1) + 3) / 2 := by
  rw [← two_mul_card_vertices]
  omega

/-! ### The cells through a vertex -/

open Classical in
/-- **The neighbours of a vertex, cell by cell.** The neighbours of `x` at level `m` are the two
other corners of each cell of level `m` with a corner at `x`, so a sum over the neighbours is a sum
over the pairs `(w, i)` with `F_w pᵢ = x`. -/
theorem sum_neighbors_eq_sum_wordMap {M : Type*} [AddCommMonoid M] (m : ℕ) (x : Plane)
    (f : Plane → M) :
    ∑ y ∈ neighbors m x, f y =
      ∑ p : (Fin m → Fin 3) × Fin 3 with sierpinskiIFS.wordMap (List.ofFn p.1) (corner p.2) = x,
        (f (sierpinskiIFS.wordMap (List.ofFn p.1) (corner (p.2 + 1))) +
          f (sierpinskiIFS.wordMap (List.ofFn p.1) (corner (p.2 + 2)))) := by
  by_cases hx : x ∈ vertices m
  swap
  · rw [Finset.sum_eq_zero fun y hy ↦ absurd (mem_vertices_of_mem_neighbors hy) hx,
      Finset.sum_eq_zero fun p hp ↦
        absurd (mem_vertices.2 ⟨p.1, p.2, (Finset.mem_filter.1 hp).2⟩) hx]
  -- The function on edges whose value at an edge `{x, y}` is `f y`, and `0` away from `x`.
  let F : Sym2 Plane → M := Sym2.lift ⟨fun a b ↦ (if a = x then f b else 0) +
    if b = x then f a else 0, fun _ _ ↦ add_comm _ _⟩
  calc ∑ y ∈ neighbors m x, f y = ∑ y ∈ neighbors m x, F s(x, y) := by
        refine Finset.sum_congr rfl fun y hy ↦ ?_
        have hyx : y ≠ x := fun h ↦ notMem_neighbors_self m x (h ▸ hy)
        simp [F, hyx]
    _ = ∑ e ∈ edges m with x ∈ e, F e := by
        rw [← sum_filter_mem_edges_eq_sum_neighbors x fun y ↦ F s(x, y),
          sum_neighbors_eq_sum_edges ⟨x, hx⟩ F]
    _ = ∑ e ∈ edges m, F e := by
        refine Finset.sum_filter_of_ne fun e _ he ↦ ?_
        induction e using Sym2.ind with
        | _ a b =>
        by_contra h
        rw [Sym2.mem_iff, not_or] at h
        simp [F, Ne.symm h.1, Ne.symm h.2] at he
    _ = _ := by
        rw [sum_edges_eq_sum_wordMap, Finset.sum_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        simp only [F, Sym2.lift_mk, ite_add_zero, Finset.sum_add_distrib]
        congr 1
        -- Reindex the sides by their second end.
        rw [← Equiv.sum_comp (Equiv.addRight (1 : Fin 3)) fun i ↦
          if sierpinskiIFS.wordMap (List.ofFn w) (corner i) = x then
            f (sierpinskiIFS.wordMap (List.ofFn w) (corner (i + 2))) else 0]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi : i + 1 + 2 = i := by
          revert i
          decide
        simp only [Equiv.coe_addRight, hi]

open Classical in
/-- The number of neighbours of `x` at level `m` is twice the number of cells of level `m` with a
corner at `x`. -/
theorem card_neighbors_eq_two_mul (m : ℕ) (x : Plane) :
    (neighbors m x).card = 2 * Finset.card {p : (Fin m → Fin 3) × Fin 3 |
      sierpinskiIFS.wordMap (List.ofFn p.1) (corner p.2) = x} := by
  rw [Finset.card_eq_sum_ones, sum_neighbors_eq_sum_wordMap, Finset.sum_const, smul_eq_mul,
    mul_comm]

open Classical in
/-- **The neighbours of an old vertex.** The neighbours at level `m + 1` of a vertex `x` of level
`m` are the midpoints of the two sides through `x` of each cell of level `m` with a corner
at `x`. -/
theorem sum_neighbors_succ_eq_sum_wordMap_midpoint {M : Type*} [AddCommMonoid M] {m : ℕ}
    {x : Plane} (hx : x ∈ vertices m) (f : Plane → M) :
    ∑ y ∈ neighbors (m + 1) x, f y =
      ∑ p : (Fin m → Fin 3) × Fin 3 with sierpinskiIFS.wordMap (List.ofFn p.1) (corner p.2) = x,
        (f (sierpinskiIFS.wordMap (List.ofFn p.1)
            (midpoint ℝ (corner p.2) (corner (p.2 + 1)))) +
          f (sierpinskiIFS.wordMap (List.ofFn p.1)
            (midpoint ℝ (corner p.2) (corner (p.2 + 2))))) := by
  -- The subcell at the corner `pᵢ` of the cell `F_w` has the word `w` followed by `i`.
  have hsnoc (w : Fin m → Fin 3) (i : Fin 3) (y : Plane) :
      sierpinskiIFS.wordMap (List.ofFn (Fin.snoc w i : Fin (m + 1) → Fin 3)) y =
        sierpinskiIFS.wordMap (List.ofFn w) (midpoint ℝ (corner i) y) := by
    rw [List.ofFn_succ', List.concat_eq_append]
    simp [IFS.wordMap_append, IFS.wordMap_cons, IFS.wordMap_nil]
  rw [sum_neighbors_eq_sum_wordMap]
  symm
  refine Finset.sum_bij (fun p _ ↦ (Fin.snoc p.1 p.2, p.2)) (fun p hp ↦ ?_) (fun p _ q _ h ↦ ?_)
    (fun p hp ↦ ?_) fun p _ ↦ by simp only [hsnoc]
  · simpa only [Finset.mem_filter, Finset.mem_univ, true_and, hsnoc, midpoint_self] using hp
  · simp only [Prod.mk.injEq] at h
    exact Prod.ext (Fin.snoc_injective2 h.1).1 h.2
  · obtain ⟨w, i⟩ := p
    obtain ⟨v, a, rfl⟩ : ∃ (v : Fin m → Fin 3) (a : Fin 3), Fin.snoc v a = w :=
      ⟨Fin.init w, w (Fin.last m), Fin.snoc_init_self w⟩
    have hw := (Finset.mem_filter.1 hp).2
    obtain rfl : a = i := by
      by_contra h
      refine wordMap_append_singleton_corner_notMem_vertices v h ?_
      rw [← hw, hsnoc] at hx
      simpa [IFS.wordMap_append, IFS.wordMap_cons, IFS.wordMap_nil] using hx
    rw [hsnoc, midpoint_self] at hw
    exact ⟨(v, a), by simpa using hw, rfl⟩

open Classical in
/-- **A non-corner vertex is a corner of two cells.** Every vertex of level `m` other than the three
corners is the image `F_w pᵢ` of a corner for exactly two pairs `(w, i)` with `w` a word of
length `m`. -/
theorem card_filter_wordMap_corner_eq_of_notMem_vertices_zero {m : ℕ} {x : Plane}
    (hx : x ∈ vertices m) (hx₀ : x ∉ vertices 0) :
    Finset.card {p : (Fin m → Fin 3) × Fin 3 |
      sierpinskiIFS.wordMap (List.ofFn p.1) (corner p.2) = x} = 2 := by
  have h := card_neighbors_eq_two_mul m x
  rw [card_neighbors_of_notMem_vertices_zero hx hx₀] at h
  omega

open Classical in
/-- **A corner is a corner of one cell.** Each corner is the image `F_w pᵢ` of a corner for exactly
one pair `(w, i)` with `w` a word of length `m`. -/
theorem card_filter_wordMap_corner_eq_corner (m : ℕ) (j : Fin 3) :
    Finset.card {p : (Fin m → Fin 3) × Fin 3 |
      sierpinskiIFS.wordMap (List.ofFn p.1) (corner p.2) = corner j} = 1 := by
  have h := card_neighbors_eq_two_mul m (corner j)
  rw [card_neighbors_corner] at h
  omega

open Classical in
/-- **Sums over the corners of the cells.** Summing a function over the corners of all the cells of
level `m` counts every vertex outside `V₀` twice and each corner of the triangle once. -/
theorem sum_wordMap_corner {M : Type*} [AddCommMonoid M] (m : ℕ) (g : Plane → M) :
    ∑ w : Fin m → Fin 3, ∑ i, g (sierpinskiIFS.wordMap (List.ofFn w) (corner i)) =
      2 • ∑ x ∈ vertices m \ vertices 0, g x + ∑ i, g (corner i) := by
  rw [← Fintype.sum_prod_type'
      fun w i ↦ g (sierpinskiIFS.wordMap (List.ofFn w) (corner i)),
    ← Finset.sum_fiberwise_of_maps_to (t := vertices m)
      (g := fun p : (Fin m → Fin 3) × Fin 3 ↦ sierpinskiIFS.wordMap (List.ofFn p.1) (corner p.2))
      fun p _ ↦ mem_vertices.2 ⟨p.1, p.2, rfl⟩,
    ← Finset.sum_sdiff (monotone_vertices (Nat.zero_le m)), ← sum_vertices_zero, Finset.smul_sum]
  have hfiber (x : Plane) : ∑ p : (Fin m → Fin 3) × Fin 3 with
      sierpinskiIFS.wordMap (List.ofFn p.1) (corner p.2) = x,
        g (sierpinskiIFS.wordMap (List.ofFn p.1) (corner p.2)) =
      Finset.card {p : (Fin m → Fin 3) × Fin 3 |
        sierpinskiIFS.wordMap (List.ofFn p.1) (corner p.2) = x} • g x :=
    Finset.sum_eq_card_nsmul fun p hp ↦ by rw [(Finset.mem_filter.1 hp).2]
  congr 1 <;> refine Finset.sum_congr rfl fun x hx ↦ ?_
  · rw [Finset.mem_sdiff] at hx
    rw [hfiber, card_filter_wordMap_corner_eq_of_notMem_vertices_zero hx.1 hx.2]
  · obtain ⟨j, rfl⟩ := mem_vertices_zero.1 hx
    rw [hfiber, card_filter_wordMap_corner_eq_corner, one_nsmul]

open Classical in
/-- There are `(3^(m+1) - 3) / 2` vertices of level `m` outside `V₀`, in a form free of division and
subtraction. -/
theorem two_mul_card_vertices_sdiff_add (m : ℕ) :
    2 * (vertices m \ vertices 0).card + 3 = 3 ^ (m + 1) := by
  have h := two_mul_card_vertices m
  have hc := Finset.card_sdiff_add_card_eq_card (monotone_vertices (Nat.zero_le m))
  rw [card_vertices_zero] at hc
  omega

end TauCeti.SierpinskiGasket
