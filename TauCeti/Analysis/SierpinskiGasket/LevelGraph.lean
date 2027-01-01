/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import TauCeti.Analysis.SierpinskiGasket.CellSeparation

/-!
# The level graphs of the Sierpiński gasket

A word `w` of length `m` has the composite map `F_w = sierpinskiIFS.wordMap (List.ofFn w)` of
the Sierpiński system, the first letter applied last, and the level-`m` cells are the images
`F_w(K)` of the gasket `K`.

The level-`m` graph approximating the gasket is realised by points of the plane:

* `vertices m` is the finite set `V_m` of the images `F_w pᵢ` of the three corners under the
  words of length `m`. A junction point shared by two cells is one element of this set.
* `edges m` is the finite set of unordered pairs `{F_w pᵢ, F_w pᵢ₊₁}`, the sides of the `3^m`
  small triangles, so that each side is one element of this set.
* `vertexSet` is the union `V_*` of all the `V_m`.

Both finite sets are built recursively from the previous level: `V_(m+1)` is the union of the
images of `V_m` under the three maps (`coe_vertices_succ`), and likewise for the
edges (`coe_edges_succ`). The levels increase (`monotone_vertices`).

The simple graph `levelGraph m` on these vertices is connected (`connected_levelGraph`), and its
edges, read as pairs of points, are `edges m` (`map_edgeFinset_levelGraph`).

The main result is `closure_vertexSet`: every attractor `K` of the Sierpiński system is the
closure of `V_*`. The corners lie in `K` because each is the fixed point of its map, so
`V_* ⊆ K`; conversely the images of a corner under all words are dense in `K`, as for any point
of the attractor of a finite system. The vertices other than the three corners are already
dense (`closure_vertexSet_sdiff_vertices_zero`). The corners are also vertices of every level,
as `cornerVertex m i`. These graphs and this density statement are the basis of
the renormalised graph energies, harmonic functions and Laplacian of Kigami's analysis on the
gasket.

## References

* J. Kigami, *Harmonic calculus on p.c.f. self-similar sets*, Trans. Amer. Math. Soc. 335
  (1993), 721–755, Definition 1.6 and Example 8.2.
* R. S. Strichartz, *Analysis on fractals*, Notices Amer. Math. Soc. 46 (1999), 1199–1208.
-/

public section

noncomputable section

open Set

namespace TauCeti.SierpinskiGasket

/-! ### The vertices of the level graphs -/

open Classical in
/-- The vertex set `V_m` of the level-`m` graph: the images `F_w pᵢ` of the three corners under
the composite maps of the words `w` of length `m`. A junction point, the image of two different
pairs `(w, i)`, is one point of this set. -/
def vertices (m : ℕ) : Finset Plane :=
  Finset.univ.image fun p : (Fin m → Fin 3) × Fin 3 ↦
    sierpinskiIFS.wordMap (List.ofFn p.1) (corner p.2)

theorem mem_vertices {m : ℕ} {x : Plane} :
    x ∈ vertices m ↔
      ∃ (w : Fin m → Fin 3) (i : Fin 3), sierpinskiIFS.wordMap (List.ofFn w) (corner i) = x := by
  simp [vertices]

/-- The image of a corner under the word `w` is a vertex of the level given by the length
of `w`. -/
theorem wordMap_corner_mem_vertices (w : List (Fin 3)) (i : Fin 3) :
    sierpinskiIFS.wordMap w (corner i) ∈ vertices w.length :=
  mem_vertices.2 ⟨w.get, i, by rw [List.ofFn_get]⟩

/-- The map of the word `w` sends the vertices of level `m` to vertices of level `|w| + m`. -/
theorem wordMap_mem_vertices_add (w : List (Fin 3)) {m : ℕ} {x : Plane} (hx : x ∈ vertices m) :
    sierpinskiIFS.wordMap w x ∈ vertices (w.length + m) := by
  obtain ⟨u, i, rfl⟩ := mem_vertices.1 hx
  simpa [IFS.wordMap_append] using wordMap_corner_mem_vertices (w ++ List.ofFn u) i

@[simp]
theorem mem_vertices_zero {x : Plane} : x ∈ vertices 0 ↔ ∃ i, corner i = x := by
  simp [mem_vertices]

/-- The level-`0` vertices are the three corners. -/
theorem coe_vertices_zero : (vertices 0 : Set Plane) = range corner := by
  ext x
  simp

/-- There are exactly three vertices of level `0`. -/
@[simp]
theorem card_vertices_zero : (vertices 0).card = 3 := by
  classical
  have h : vertices 0 = Finset.univ.image corner := by
    ext x
    simp
  rw [h, Finset.card_image_of_injective _ corner_injective, Finset.card_univ, Fintype.card_fin]

/-- A sum over the level-`0` vertices is a sum over the three corners. -/
theorem sum_vertices_zero {M : Type*} [AddCommMonoid M] (g : Plane → M) :
    ∑ x ∈ vertices 0, g x = ∑ i, g (corner i) := by
  classical
  rw [← Finset.sum_image (f := g) corner_injective.injOn]
  exact Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl

theorem mem_vertices_succ {m : ℕ} {x : Plane} :
    x ∈ vertices (m + 1) ↔ ∃ i, ∃ y ∈ vertices m, cellMap i y = x := by
  constructor
  · rw [mem_vertices]
    rintro ⟨w, j, rfl⟩
    exact ⟨w 0, _, mem_vertices.2 ⟨fun k ↦ w k.succ, j, rfl⟩, by simp [List.ofFn_succ]⟩
  · rintro ⟨i, y, hy, rfl⟩
    obtain ⟨w, j, rfl⟩ := mem_vertices.1 hy
    simpa using wordMap_corner_mem_vertices (i :: List.ofFn w) j

/-- The vertices of level `m + 1` are the images of the vertices of level `m` under the three
cell maps. -/
theorem coe_vertices_succ (m : ℕ) :
    (vertices (m + 1) : Set Plane) = ⋃ i, cellMap i '' vertices m := by
  ext x
  simp [mem_vertices_succ]

theorem cellMap_mem_vertices_succ {m : ℕ} (i : Fin 3) {x : Plane} (hx : x ∈ vertices m) :
    cellMap i x ∈ vertices (m + 1) :=
  mem_vertices_succ.2 ⟨i, x, hx, rfl⟩

theorem vertices_subset_vertices_succ (m : ℕ) : vertices m ⊆ vertices (m + 1) := by
  induction m with
  | zero =>
    intro x hx
    obtain ⟨i, rfl⟩ := mem_vertices_zero.1 hx
    simpa only [(isFixedPt_cellMap i).eq] using
      cellMap_mem_vertices_succ i (mem_vertices_zero.2 ⟨i, rfl⟩)
  | succ m ih =>
    intro x hx
    obtain ⟨i, y, hy, rfl⟩ := mem_vertices_succ.1 hx
    exact cellMap_mem_vertices_succ i (ih hy)

/-- The vertex sets increase with the level. -/
theorem monotone_vertices : Monotone vertices :=
  monotone_nat_of_le_succ vertices_subset_vertices_succ

/-- Each corner is a vertex of every level. -/
@[simp]
theorem corner_mem_vertices (m : ℕ) (i : Fin 3) : corner i ∈ vertices m :=
  monotone_vertices (Nat.zero_le m) (mem_vertices_zero.2 ⟨i, rfl⟩)

/-- The corner `pᵢ` as a vertex of `V_m`. -/
def cornerVertex (m : ℕ) (i : Fin 3) : ↥(vertices m) :=
  ⟨corner i, corner_mem_vertices m i⟩

@[simp]
theorem coe_cornerVertex (m : ℕ) (i : Fin 3) : (cornerVertex m i : Plane) = corner i :=
  (rfl)

/-- The vertices of level `m` that are corners are exactly the vertices `cornerVertex m i`. -/
theorem exists_cornerVertex_eq_iff {m : ℕ} {x : ↥(vertices m)} :
    (∃ i, cornerVertex m i = x) ↔ (x : Plane) ∈ vertices 0 := by
  simp [Subtype.ext_iff]

/-! ### The edges of the level graphs -/

open Classical in
/-- The edge set of the level-`m` graph: the three sides `{F_w pᵢ, F_w pᵢ₊₁}` of every cell of
level `m`, as unordered pairs of points, so that a side shared by two words is one edge. -/
def edges (m : ℕ) : Finset (Sym2 Plane) :=
  Finset.univ.image fun p : (Fin m → Fin 3) × Fin 3 ↦
    s(sierpinskiIFS.wordMap (List.ofFn p.1) (corner p.2),
      sierpinskiIFS.wordMap (List.ofFn p.1) (corner (p.2 + 1)))

theorem mem_edges {m : ℕ} {e : Sym2 Plane} :
    e ∈ edges m ↔
      ∃ (w : Fin m → Fin 3) (i : Fin 3),
        s(sierpinskiIFS.wordMap (List.ofFn w) (corner i),
          sierpinskiIFS.wordMap (List.ofFn w) (corner (i + 1))) = e := by
  simp [edges]

/-- The image of a side of the triangle under the word `w` is an edge of the level given by the
length of `w`. -/
theorem mk_wordMap_corner_mem_edges (w : List (Fin 3)) (i : Fin 3) :
    s(sierpinskiIFS.wordMap w (corner i), sierpinskiIFS.wordMap w (corner (i + 1))) ∈
      edges w.length :=
  mem_edges.2 ⟨w.get, i, by rw [List.ofFn_get]⟩

@[simp]
theorem mem_edges_zero {e : Sym2 Plane} : e ∈ edges 0 ↔ ∃ i, s(corner i, corner (i + 1)) = e := by
  simp [mem_edges]

/-- The level-`0` edges are the three sides of the triangle. -/
theorem coe_edges_zero :
    (edges 0 : Set (Sym2 Plane)) = range fun i ↦ s(corner i, corner (i + 1)) := by
  ext e
  simp

/-- The three sides `s(pᵢ, pᵢ₊₁)` of the triangle are different edges. -/
theorem mk_corner_corner_add_one_injective :
    Function.Injective fun i : Fin 3 ↦ s(corner i, corner (i + 1)) := by
  intro i j h
  have hcoord := congrArg (Sym2.map fun x : Plane ↦ x 0) h
  fin_cases i <;> fin_cases j <;> norm_num [Sym2.eq_iff, corner_apply_zero] at hcoord <;> rfl

/-- A sum over the level-`0` edges is a sum over the three sides `s(pᵢ, pᵢ₊₁)` of the
triangle. -/
theorem sum_edges_zero {M : Type*} [AddCommMonoid M] (f : Sym2 Plane → M) :
    ∑ e ∈ edges 0, f e = ∑ i : Fin 3, f s(corner i, corner (i + 1)) := by
  classical
  have he : edges 0 = Finset.univ.image fun i : Fin 3 ↦ s(corner i, corner (i + 1)) := by
    ext e
    simp
  rw [he, Finset.sum_image mk_corner_corner_add_one_injective.injOn]

theorem mem_edges_succ {m : ℕ} {e : Sym2 Plane} :
    e ∈ edges (m + 1) ↔ ∃ i, ∃ e' ∈ edges m, e'.map (cellMap i) = e := by
  constructor
  · rw [mem_edges]
    rintro ⟨w, j, rfl⟩
    exact ⟨w 0, _, mem_edges.2 ⟨fun k ↦ w k.succ, j, rfl⟩, by simp [List.ofFn_succ]⟩
  · rintro ⟨i, e', he', rfl⟩
    obtain ⟨w, j, rfl⟩ := mem_edges.1 he'
    simpa using mk_wordMap_corner_mem_edges (i :: List.ofFn w) j

/-- The edges of level `m + 1` are the images of the edges of level `m` under the three cell
maps. -/
theorem coe_edges_succ (m : ℕ) :
    (edges (m + 1) : Set (Sym2 Plane)) = ⋃ i, Sym2.map (cellMap i) '' edges m := by
  ext e
  simp [mem_edges_succ]

/-- Both ends of an edge of level `m` are vertices of level `m`. -/
theorem mem_vertices_of_mem_edges {m : ℕ} {e : Sym2 Plane} (he : e ∈ edges m) {x : Plane}
    (hx : x ∈ e) : x ∈ vertices m := by
  obtain ⟨w, i, rfl⟩ := mem_edges.1 he
  rcases Sym2.mem_iff.1 hx with rfl | rfl
  · exact mem_vertices.2 ⟨w, i, rfl⟩
  · exact mem_vertices.2 ⟨w, i + 1, rfl⟩

open Classical in
/-- A sum over the neighbours `y` of a vertex `x` in the level-`m` graph of a function of the edge
`s(x, y)` is the sum of that function over the edges of level `m` through `x`. -/
theorem sum_neighbors_eq_sum_edges {M : Type*} [AddCommMonoid M] {m : ℕ} (x : ↥(vertices m))
    (f : Sym2 Plane → M) :
    ∑ y : ↥(vertices m) with s(x.val, y.val) ∈ edges m, f s(x.val, y.val) =
      ∑ e ∈ edges m with x.val ∈ e, f e := by
  refine Finset.sum_bij (fun y _ ↦ s(x.val, y.val)) (fun y hy ↦ ?_) (fun y _ z _ h ↦ ?_)
    (fun e he ↦ ?_) (fun y _ ↦ rfl)
  · exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hy).2, Sym2.mem_mk_left _ _⟩
  · exact Subtype.ext (Sym2.congr_right.1 h)
  · obtain ⟨he, hx⟩ := Finset.mem_filter.1 he
    obtain ⟨b, rfl⟩ := Sym2.mem_iff_exists.1 hx
    exact ⟨⟨b, mem_vertices_of_mem_edges he (Sym2.mem_mk_right _ _)⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩, rfl⟩

/-- No side of a cell degenerates to a loop. -/
theorem not_isDiag_of_mem_edges {m : ℕ} {e : Sym2 Plane} (he : e ∈ edges m) : ¬e.IsDiag := by
  induction m generalizing e with
  | zero =>
    obtain ⟨i, rfl⟩ := mem_edges_zero.mp he
    rw [Sym2.mk_isDiag_iff]
    intro h
    fin_cases i <;> exact absurd (corner_injective h) (by decide)
  | succ m ih =>
    obtain ⟨i, e, he₀, rfl⟩ := mem_edges_succ.mp he
    exact fun h ↦ ih he₀ ((Sym2.isDiag_map (cellMap_injective i)).mp h)

/-- A point paired with itself is never a level edge. -/
@[simp]
theorem mk_self_notMem_edges (m : ℕ) (x : Plane) : s(x, x) ∉ edges m :=
  fun h ↦ not_isDiag_of_mem_edges h (Sym2.mk_isDiag_iff.mpr rfl)

/-- A vertex of level `n`, as a vertex of level `n + 1`. -/
def succInclusion (n : ℕ) (x : ↥(vertices n)) : ↥(vertices (n + 1)) :=
  ⟨x, vertices_subset_vertices_succ n x.property⟩

/-- The vertex inclusion preserves the underlying point in the plane. -/
@[simp]
theorem coe_succInclusion (x : ↥(vertices n)) :
    (succInclusion n x : Plane) = x :=
  (rfl)

/-- The simple graph on the actual vertices of level `m`, with the sides of cells as edges. -/
def levelGraph (m : ℕ) : SimpleGraph ↥(vertices m) where
  Adj x y := s(x.val, y.val) ∈ edges m
  symm := ⟨fun x y h ↦ by rwa [Sym2.eq_swap]⟩
  loopless := ⟨fun x ↦ mk_self_notMem_edges m x.val⟩

@[simp]
theorem levelGraph_adj {m : ℕ} {x y : ↥(vertices m)} :
    (levelGraph m).Adj x y ↔ s(x.val, y.val) ∈ edges m := by rfl

/-- The edges of the level graph, read as unordered pairs of points of the plane, are the edges of
level `m`. -/
theorem map_edgeFinset_levelGraph (m : ℕ) [Fintype (levelGraph m).edgeSet] :
    (levelGraph m).edgeFinset.map (Function.Embedding.subtype (· ∈ vertices m)).sym2Map =
      edges m := by
  ext e
  induction e using Sym2.ind with
  | _ a b =>
  simp only [Finset.mem_map, SimpleGraph.mem_edgeFinset]
  constructor
  · rintro ⟨e, he, hab⟩
    induction e using Sym2.ind with
    | _ x y =>
    simp only [Function.Embedding.sym2Map_apply, Sym2.map_mk,
      Function.Embedding.coe_subtype] at hab
    exact hab ▸ levelGraph_adj.1 ((SimpleGraph.mem_edgeSet _).1 he)
  · intro he
    exact ⟨s(⟨a, mem_vertices_of_mem_edges he (Sym2.mem_mk_left a b)⟩,
      ⟨b, mem_vertices_of_mem_edges he (Sym2.mem_mk_right a b)⟩),
      (SimpleGraph.mem_edgeSet _).2 (levelGraph_adj.2 he), rfl⟩

private def cellHom (m : ℕ) (i : Fin 3) : levelGraph m →g levelGraph (m + 1) where
  toFun x := ⟨cellMap i x.val, cellMap_mem_vertices_succ i x.property⟩
  map_rel' h := levelGraph_adj.mpr (mem_edges_succ.mpr ⟨i, _, levelGraph_adj.mp h, rfl⟩)

/-- The level graph is connected at every scale. -/
theorem connected_levelGraph (m : ℕ) : (levelGraph m).Connected := by
  have : Nonempty ↥(vertices m) := ⟨⟨corner 0, corner_mem_vertices m 0⟩⟩
  constructor
  clear this
  induction m with
  | zero =>
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    obtain ⟨i, rfl⟩ := mem_vertices_zero.mp hx
    obtain ⟨j, rfl⟩ := mem_vertices_zero.mp hy
    have cases : ∀ i j : Fin 3, i = j ∨ i + 1 = j ∨ j + 1 = i := by decide
    rcases cases i j with rfl | rfl | rfl
    · exact .refl _
    · exact (levelGraph_adj.mpr (mem_edges_zero.mpr ⟨i, rfl⟩)).reachable
    · exact (levelGraph_adj.mpr (mem_edges_zero.mpr ⟨j, Sym2.eq_swap⟩)).reachable
  | succ m ih =>
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    obtain ⟨i, a, ha, rfl⟩ := mem_vertices_succ.mp hx
    obtain ⟨j, b, hb, rfl⟩ := mem_vertices_succ.mp hy
    let p (k : Fin 3) : ↥(vertices m) := ⟨corner k, corner_mem_vertices m k⟩
    have meet : cellHom m i (p j) = cellHom m j (p i) :=
      Subtype.ext (cellMap_corner_comm i j)
    have left := (ih ⟨a, ha⟩ (p j)).map (cellHom m i)
    rw [meet] at left
    exact left.trans ((ih (p i) ⟨b, hb⟩).map (cellHom m j))

/-! ### The vertices are dense in the gasket -/

/-- The set `V_*` of the vertices of all levels. -/
def vertexSet : Set Plane :=
  ⋃ m, (vertices m : Set Plane)

@[simp]
theorem mem_vertexSet {x : Plane} : x ∈ vertexSet ↔ ∃ m, x ∈ vertices m := by
  simp [vertexSet]

theorem vertices_subset_vertexSet (m : ℕ) : (vertices m : Set Plane) ⊆ vertexSet :=
  subset_iUnion (fun m ↦ (vertices m : Set Plane)) m

/-- The image of a corner under a word is a vertex of `V_*`. -/
theorem wordMap_corner_mem_vertexSet (w : List (Fin 3)) (i : Fin 3) :
    sierpinskiIFS.wordMap w (corner i) ∈ vertexSet :=
  vertices_subset_vertexSet _ (wordMap_corner_mem_vertices w i)

/-- The image of the midpoint of a side under a word is a vertex of `V_*`: it is the image
`F_{w ++ [j]}(pₖ)` of a corner under a longer word. -/
theorem wordMap_midpoint_mem_vertexSet (w : List (Fin 3)) (j k : Fin 3) :
    sierpinskiIFS.wordMap w (midpoint ℝ (corner j) (corner k)) ∈ vertexSet := by
  have h := wordMap_corner_mem_vertexSet (w ++ [j]) k
  simpa [IFS.wordMap_append, IFS.wordMap_cons, IFS.wordMap_nil] using h

/-- Every vertex lies, at each level `m`, in the image of `V_*` under the map of a word of
length `m`. -/
theorem exists_mem_wordMap_image_vertexSet {x : Plane} (hx : x ∈ vertexSet) (m : ℕ) :
    ∃ u : List (Fin 3), u.length = m ∧ x ∈ sierpinskiIFS.wordMap u '' vertexSet := by
  -- Write `x` as a vertex of a level at least `m` and split off the first `m` letters.
  obtain ⟨n, hn⟩ := mem_vertexSet.1 hx
  obtain ⟨w, j, rfl⟩ := mem_vertices.1 (monotone_vertices (Nat.le_add_left n m) hn)
  refine ⟨(List.ofFn w).take m, by simp, sierpinskiIFS.wordMap ((List.ofFn w).drop m) (corner j),
    wordMap_corner_mem_vertexSet _ j, ?_⟩
  exact sierpinskiIFS.wordMap_take_wordMap_drop m _ _

/-- Every word map of the Sierpiński system maps `V_*` into itself. -/
theorem mapsTo_wordMap_vertexSet (w : List (Fin 3)) :
    MapsTo (sierpinskiIFS.wordMap w) vertexSet vertexSet :=
  sierpinskiIFS.mapsTo_wordMap (fun i x hx ↦ by
    obtain ⟨m, hm⟩ := mem_vertexSet.1 hx
    rw [sierpinskiIFS_apply]
    exact mem_vertexSet.2 ⟨m + 1, cellMap_mem_vertices_succ i hm⟩) w

/-- All vertices lie in the closed triangle spanned by the boundary. -/
theorem vertexSet_subset_convexHull : vertexSet ⊆ convexHull ℝ (range corner) := by
  intro x hx
  obtain ⟨n, hn⟩ := mem_vertexSet.mp hx
  obtain ⟨w, j, rfl⟩ := mem_vertices.mp hn
  exact mapsTo_wordMap_convexHull _ (subset_convexHull ℝ _ (mem_range_self j))

/-- The vertices in a closed cell triangle are exactly the images of vertices under
the corresponding word map, including at junctions with other cells. -/
theorem wordMap_image_vertexSet_eq_inter (w : List (Fin 3)) :
    sierpinskiIFS.wordMap w '' vertexSet =
      vertexSet ∩ sierpinskiIFS.wordMap w '' convexHull ℝ (range corner) := by
  refine Subset.antisymm (subset_inter (mapsTo_wordMap_vertexSet w).image_subset
    (image_mono vertexSet_subset_convexHull)) ?_
  rintro x ⟨hx, hw⟩
  obtain ⟨v, hv, hxv⟩ := exists_mem_wordMap_image_vertexSet hx w.length
  rcases eq_or_ne w v with rfl | hne
  · exact hxv
  -- If another cell supplied the vertex, the two cells meet at a corner.
  obtain ⟨j, _, hj, _⟩ := exists_common_corner_of_mem_inter hv.symm hne
    ⟨hw, image_mono vertexSet_subset_convexHull hxv⟩
  exact ⟨corner j, vertices_subset_vertexSet 0 (corner_mem_vertices 0 j), hj.symm⟩

/-- Every vertex lies in every attractor of the Sierpiński system. -/
theorem vertexSet_subset_of_isAttractor {K : Set Plane} (hK : sierpinskiIFS.IsAttractor K) :
    vertexSet ⊆ K := by
  intro x hx
  obtain ⟨m, hm⟩ := mem_vertexSet.1 hx
  obtain ⟨w, i, rfl⟩ := mem_vertices.1 hm
  exact hK.wordMap_image_subset _ (mem_image_of_mem _ (corner_mem_of_isAttractor hK i))

/-- **The vertices are dense in the gasket.** Every attractor of the Sierpiński system is the
closure of the set `V_*` of the vertices of all levels. -/
theorem closure_vertexSet {K : Set Plane} (hK : sierpinskiIFS.IsAttractor K) :
    closure vertexSet = K := by
  refine (closure_minimal (vertexSet_subset_of_isAttractor hK) hK.isCompact.isClosed).antisymm ?_
  rw [← hK.closure_range_wordMap (corner_mem_of_isAttractor hK 0)]
  exact closure_mono (range_subset_iff.2 fun w ↦ wordMap_corner_mem_vertexSet w 0)

/-- **The non-corner vertices are dense in the gasket.** Every attractor of the Sierpiński system
is the closure of the vertices of all levels other than the three corners, so a function
continuous on the attractor is determined by its values at the non-corner vertices. -/
theorem closure_vertexSet_sdiff_vertices_zero {K : Set Plane}
    (hK : sierpinskiIFS.IsAttractor K) : closure (vertexSet \ (vertices 0 : Set Plane)) = K := by
  refine (closure_minimal (sdiff_subset.trans (vertexSet_subset_of_isAttractor hK))
    hK.isCompact.isClosed).antisymm ?_
  have hT (j : Fin 3) : corner j ∈ convexHull ℝ (range corner) :=
    subset_convexHull ℝ _ (mem_range_self j)
  have hq : cellMap 0 (corner 1) ∈ vertices 1 :=
    cellMap_mem_vertices_succ 0 (corner_mem_vertices 0 1)
  rw [← hK.closure_range_wordMap (vertexSet_subset_of_isAttractor hK
    (vertices_subset_vertexSet 1 hq))]
  refine closure_mono (range_subset_iff.2 fun w ↦ ⟨?_, fun h ↦ ?_⟩)
  · have h := wordMap_corner_mem_vertices (w ++ [0]) 1
    rw [sierpinskiIFS.wordMap_append] at h
    exact vertices_subset_vertexSet _ (by simpa using h)
  -- The image of `cellMap 0 (corner 1) = cellMap 1 (corner 0)` under `w` lies in the cells of
  -- both words `w ++ [0]` and `w ++ [1]`, but only a constant word has a corner in its cell.
  obtain ⟨i, hi⟩ := mem_vertices_zero.1 h
  have h₀ := (corner_mem_wordMap_image_convexHull_iff (w := w ++ [0]) (i := i)).1
    ⟨corner 1, hT 1, by
      simp only [IFS.wordMap_append, IFS.wordMap_cons, IFS.wordMap_nil, Function.comp_apply,
        id_eq, sierpinskiIFS_apply]
      exact hi.symm⟩
  have h₁ := (corner_mem_wordMap_image_convexHull_iff (w := w ++ [1]) (i := i)).1
    ⟨corner 0, hT 0, by
      simp only [IFS.wordMap_append, IFS.wordMap_cons, IFS.wordMap_nil, Function.comp_apply,
        id_eq, sierpinskiIFS_apply]
      rw [cellMap_corner_comm]
      exact hi.symm⟩
  simp only [List.length_append, List.length_singleton] at h₀ h₁
  simpa using List.append_cancel_left (h₀.trans h₁.symm)

end TauCeti.SierpinskiGasket
