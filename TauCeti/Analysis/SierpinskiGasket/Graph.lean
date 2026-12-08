/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Sym.Sym2
public import TauCeti.Analysis.SierpinskiGasket.Basic
public import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.Similarity.Basic

/-!
# The approximating graphs of the Sierpiński gasket

A word of length `m` selects a triangular cell. The vertices of the level-`m` graph are the
images of the three original corners in these cells, and the edges are the images of the three
original sides, viewed as unordered pairs. Equality of points in the plane identifies vertices
at a junction.

The successor graph is the union of the three images of the previous graph under the corner
contractions. The vertex sets are nested because each corner is fixed by its own contraction.

The self-similar system and its vertex sets are those of Kigami, *Harmonic calculus on p.c.f.
self-similar sets*, Definition 1.6 and Example 8.2.
-/

public section

open Set
open scoped NNReal

noncomputable section

namespace TauCeti.SierpinskiGasket

/-- The three corners of the Sierpiński triangle are distinct. -/
theorem corner_injective : Function.Injective corner := by
  intro i j h
  have hcoord := congrArg (fun x : Plane ↦ x 0) h
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num at hcoord

/-- The iterated function system of the three half-scale corner contractions. -/
def sierpinskiIFS : IFS (Fin 3) Plane where
  toFun := cellMap
  ratio _ := 1 / 2
  ratio_pos _ := by norm_num
  ratio_lt_one _ := by norm_num
  lipschitz := lipschitzWith_cellMap

/-- The map of the Sierpiński system at index `i` is the contraction towards `corner i`. -/
@[simp]
theorem sierpinskiIFS_apply (i : Fin 3) : sierpinskiIFS i = cellMap i :=
  (rfl)

/-- All maps of the Sierpiński system have ratio `1 / 2`. -/
@[simp]
theorem sierpinskiIFS_ratio (i : Fin 3) : sierpinskiIFS.ratio i = 1 / 2 :=
  (rfl)

/-- The Sierpiński system scales distances by its prescribed ratios. -/
theorem isSimilarity_sierpinskiIFS : sierpinskiIFS.IsSimilarity := by
  constructor
  intro i x y
  rw [sierpinskiIFS_apply, sierpinskiIFS_ratio, dist_cellMap]
  push_cast
  ring

/-- The composition along a word of length `m`, with its first letter applied last. -/
def wordMap {m : ℕ} (w : Fin m → Fin 3) : Plane → Plane :=
  sierpinskiIFS.wordMap (List.ofFn w)

/-- The tuple word uses the same composition as its list of letters. -/
theorem wordMap_eq {m : ℕ} (w : Fin m → Fin 3) :
    wordMap w = sierpinskiIFS.wordMap (List.ofFn w) :=
  (rfl)

/-- The empty word acts by the identity. -/
@[simp]
theorem wordMap_zero (w : Fin 0 → Fin 3) : wordMap w = id := by
  simp [wordMap]

/-- Prepending a letter makes its contraction the outermost map. -/
@[simp]
theorem wordMap_cons {m : ℕ} (i : Fin 3) (w : Fin m → Fin 3) :
    wordMap (Fin.cons i w) = cellMap i ∘ wordMap w := by
  simp [wordMap]

/-- Appending a letter makes its contraction the innermost map. -/
@[simp]
theorem wordMap_snoc {m : ℕ} (w : Fin m → Fin 3) (i : Fin 3) :
    wordMap (Fin.snoc w i) = wordMap w ∘ cellMap i := by
  simp only [wordMap_eq, List.ofFn_succ', Fin.snoc_castSucc, Fin.snoc_last, List.concat_eq_append,
    IFS.wordMap_append, IFS.wordMap_cons, IFS.wordMap_nil, sierpinskiIFS_apply, Function.comp_id]

/-- A word of length `m` scales Euclidean distances by `(1 / 2)^m`. -/
theorem dist_wordMap {m : ℕ} (w : Fin m → Fin 3) (x y : Plane) :
    dist (wordMap w x) (wordMap w y) = (1 / 2 : ℝ) ^ m * dist x y := by
  rw [wordMap_eq, isSimilarity_sierpinskiIFS.dist_wordMap]
  simp [IFS.wordRatio_ofFn]

/-- The map of every word is injective. -/
theorem wordMap_injective {m : ℕ} (w : Fin m → Fin 3) : Function.Injective (wordMap w) := by
  intro x y h
  have hd := dist_wordMap w x y
  rw [h, dist_self, eq_comm, mul_eq_zero] at hd
  exact dist_eq_zero.mp (hd.resolve_left (by positivity))

open scoped Classical in
/-- The level-`m` vertices, with coincident corners of cells identified. -/
def vertices (m : ℕ) : Finset Plane :=
  Finset.univ.image fun wi : (Fin m → Fin 3) × Fin 3 ↦ wordMap wi.1 (corner wi.2)

/-- A level vertex is a corner of some cell of that level. -/
theorem mem_vertices {m : ℕ} {x : Plane} :
    x ∈ vertices m ↔ ∃ (w : Fin m → Fin 3) (i : Fin 3), wordMap w (corner i) = x := by
  simp [vertices, Prod.exists]

open scoped Classical in
/-- At level zero the vertices are the three original corners. -/
@[simp]
theorem vertices_zero : vertices 0 = Finset.univ.image corner := by
  ext x
  simp [mem_vertices]

open scoped Classical in
/-- The successor vertices are the union of the three images of the previous level. -/
theorem vertices_succ (m : ℕ) :
    vertices (m + 1) = Finset.univ.biUnion fun i ↦ (vertices m).image (cellMap i) := by
  ext x
  simp only [mem_vertices, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image, true_and]
  constructor
  · rintro ⟨w, j, rfl⟩
    refine ⟨w 0, wordMap (Fin.tail w) (corner j), ⟨Fin.tail w, j, rfl⟩, ?_⟩
    simpa only [wordMap_cons, Function.comp_apply] using
      congrArg (fun v ↦ wordMap v (corner j)) (Fin.cons_self_tail w)
  · rintro ⟨i, _, ⟨w, j, rfl⟩, rfl⟩
    exact ⟨Fin.cons i w, j, by simp⟩

/-- The vertex sets are nested across levels. -/
theorem vertices_mono : Monotone vertices := by
  apply monotone_nat_of_le_succ
  intro m x hx
  obtain ⟨w, i, rfl⟩ := mem_vertices.mp hx
  exact mem_vertices.mpr ⟨Fin.snoc w i, i, by simp⟩

/-- Every original corner is a vertex at every level. -/
theorem corner_mem_vertices (m : ℕ) (i : Fin 3) : corner i ∈ vertices m :=
  vertices_mono (Nat.zero_le m) (by simp)

open scoped Classical in
/-- The level-`m` edges are the unordered pairs of successive corners in each cell. -/
def edges (m : ℕ) : Finset (Sym2 Plane) :=
  Finset.univ.image fun wi : (Fin m → Fin 3) × Fin 3 ↦
    s(wordMap wi.1 (corner wi.2), wordMap wi.1 (corner (wi.2 + 1)))

/-- A level edge joins two cyclically successive corners of some cell of that level. -/
theorem mem_edges {m : ℕ} {e : Sym2 Plane} :
    e ∈ edges m ↔ ∃ (w : Fin m → Fin 3) (i : Fin 3),
      s(wordMap w (corner i), wordMap w (corner (i + 1))) = e := by
  simp [edges, Prod.exists]

open scoped Classical in
/-- The level-zero edges are the three sides of the original triangle. -/
@[simp]
theorem edges_zero :
    edges 0 = Finset.univ.image fun i : Fin 3 ↦ s(corner i, corner (i + 1)) := by
  ext e
  simp [mem_edges]

open scoped Classical in
/-- The successor edges are the union of the three images of the previous level. -/
theorem edges_succ (m : ℕ) :
    edges (m + 1) = Finset.univ.biUnion fun i ↦ (edges m).image (Sym2.map (cellMap i)) := by
  ext e
  simp only [mem_edges, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image, true_and]
  constructor
  · rintro ⟨w, j, rfl⟩
    refine ⟨w 0, _, ⟨Fin.tail w, j, rfl⟩, ?_⟩
    simpa only [Sym2.map_mk, wordMap_cons, Function.comp_apply] using
      congrArg (fun v ↦ s(wordMap v (corner j), wordMap v (corner (j + 1)))) (Fin.cons_self_tail w)
  · rintro ⟨i, _, ⟨w, j, rfl⟩, rfl⟩
    exact ⟨Fin.cons i w, j, by simp⟩

/-- Both endpoints of a level edge are level vertices. -/
theorem mem_vertices_of_mem_edges {m : ℕ} {e : Sym2 Plane} (he : e ∈ edges m)
    {x : Plane} (hx : x ∈ e) : x ∈ vertices m := by
  obtain ⟨w, i, rfl⟩ := mem_edges.mp he
  rcases Sym2.mem_iff.mp hx with rfl | rfl
  · exact mem_vertices.mpr ⟨w, i, rfl⟩
  · exact mem_vertices.mpr ⟨w, i + 1, rfl⟩

/-- Every level edge has distinct endpoints. -/
theorem not_isDiag_of_mem_edges {m : ℕ} {e : Sym2 Plane} (he : e ∈ edges m) : ¬ e.IsDiag := by
  obtain ⟨w, i, rfl⟩ := mem_edges.mp he
  intro h
  have hi := corner_injective (wordMap_injective w (Sym2.mk_isDiag_iff.mp h))
  exact one_ne_zero (left_eq_add.mp hi)

/-- The vertices occurring at any finite level. -/
def vertexSet : Set Plane := ⋃ m, ↑(vertices m)

/-- A point of the vertex set occurs at some level. -/
@[simp]
theorem mem_vertexSet {x : Plane} : x ∈ vertexSet ↔ ∃ m, x ∈ vertices m := by
  simp [vertexSet]

/-- The vertices of every level lie in the union of the levels. -/
theorem vertices_subset_vertexSet (m : ℕ) : (vertices m : Set Plane) ⊆ vertexSet :=
  subset_iUnion (fun n ↦ (vertices n : Set Plane)) m

end TauCeti.SierpinskiGasket
