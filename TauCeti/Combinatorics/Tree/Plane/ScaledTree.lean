/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import TauCeti.Combinatorics.Tree.Plane.Graph.Basic
public import TauCeti.MeasureTheory.MeasurableSpace.List
public import TauCeti.Probability.Distributions.Uniform.Finite.Basic

/-!
# Plane trees as rescaled metric spaces

A plane tree `t` and a real number `a` give a finite metric space `TauCeti.ScaledTree t a`: the
vertices of `t`, with `|a|` times the number of edges between them as distance. It carries the root
of `t` and the uniform probability measure on the vertices. In this form a plane tree can be
compared with a compact real tree; for instance, a uniform random plane tree with `n` vertices has a
scaling limit when `a` is of order `n^(-1/2)`.

For `a = 0` all vertices are at distance `0`. So `TauCeti.ScaledTree t a` is defined as a separation
quotient: for `a ≠ 0` it is the set of vertices, and for `a = 0` it is a point.

## Main definitions

* `TauCeti.ScaledTree t a`: the metric space of the vertices of `t`, with edges of length `|a|`.
* `TauCeti.ScaledTree.vertex t a u`, `TauCeti.ScaledTree.root t a`: the vertex `u` of `t`, and the
  root of `t`, as points of `ScaledTree t a`.
* `TauCeti.ScaledTree.uniformVertex t a`: the law of a uniform vertex.
* `TauCeti.ScaledTree.lift`: the descent to `ScaledTree t a` of a function on the vertices.

## Main statements

* `TauCeti.ScaledTree.dist_vertex`: the distance of two vertices is `|a|` times the number of edges
  between them.
* `TauCeti.ScaledTree.vertex_eq_vertex_iff`: two vertices give the same point exactly when they are
  equal or `a = 0`.
* `TauCeti.ScaledTree.iSup_dist_root`, `TauCeti.ScaledTree.diam_univ`: the largest distance to the
  root is `|a|` times the height of `t`, and the diameter is `|a|` times that of the graph of `t`.

## References

* J.-F. Le Gall and G. Miermont, *Scaling limits of random trees and planar maps*, Clay
  Mathematics Proceedings 15 (2012), arXiv:1101.4856v2, Theorem 3.9, p. 21, for rescaled
  plane trees as metric spaces.
* I. Kortchemski, *random-trees-lean* v1.0.1, github.com/igor-kortchemski/random-trees-lean,
  module `BGW.Tree.Geometry`: an earlier formalization of the metric space of the vertices, for
  edges of length `1`.
-/

public noncomputable section

open MeasureTheory

namespace TauCeti

variable {α : Type*}

/-- The vertices of `t` with `|a|` times the number of edges between them as pseudodistance (a type
synonym of `TreeVertex t`). -/
def ScaledVertexPseudo (t : PlaneTree α) (_a : ℝ) : Type :=
  TreeVertex t

/-- The identity of the vertices of `t`, as a map to `ScaledVertexPseudo t a`. -/
def ScaledVertexPseudo.equiv (t : PlaneTree α) (a : ℝ) : TreeVertex t ≃ ScaledVertexPseudo t a :=
  Equiv.refl _

/-- The pseudodistance `|a|` times the number of edges. -/
instance (t : PlaneTree α) (a : ℝ) : PseudoMetricSpace (ScaledVertexPseudo t a) where
  dist u v := |a| * ((ScaledVertexPseudo.equiv t a).symm u).val.addressDist
    ((ScaledVertexPseudo.equiv t a).symm v).val
  dist_self u := by simp
  dist_comm u v := by rw [List.addressDist_comm]
  dist_triangle u v w := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast List.addressDist_triangle _ _ _)
      (abs_nonneg a)

/-- The distance of `ScaledVertexPseudo t a` is `|a|` times the number of edges. -/
@[simp]
theorem ScaledVertexPseudo.dist_equiv (t : PlaneTree α) (a : ℝ) (u v : TreeVertex t) :
    dist (equiv t a u) (equiv t a v) = |a| * u.val.addressDist v.val :=
  (rfl)

/-- **The plane tree `t` with edges of length `|a|`**: the metric space of its vertices, with `|a|`
times the number of edges between them as distance. It is a point when `a = 0`. -/
def ScaledTree (t : PlaneTree α) (a : ℝ) : Type :=
  SeparationQuotient (ScaledVertexPseudo t a)

instance (t : PlaneTree α) (a : ℝ) : MetricSpace (ScaledTree t a) :=
  inferInstanceAs (MetricSpace (SeparationQuotient (ScaledVertexPseudo t a)))

namespace ScaledTree

/-- The vertex `u` of `t`, as a point of `ScaledTree t a`. -/
def vertex (t : PlaneTree α) (a : ℝ) (u : TreeVertex t) : ScaledTree t a :=
  SeparationQuotient.mk (ScaledVertexPseudo.equiv t a u)

/-- The root `[]` of `t`, as a point of `ScaledTree t a`. -/
def root (t : PlaneTree α) (a : ℝ) : ScaledTree t a :=
  vertex t a ⟨[], t.nil_mem_vertices⟩

/-- The root is the vertex `[]`. -/
theorem root_def (t : PlaneTree α) (a : ℝ) : root t a = vertex t a ⟨[], t.nil_mem_vertices⟩ :=
  (rfl)

instance (t : PlaneTree α) (a : ℝ) : Nonempty (ScaledTree t a) :=
  ⟨root t a⟩

/-- Every point of `ScaledTree t a` is a vertex of `t`. -/
theorem surjective_vertex (t : PlaneTree α) (a : ℝ) : Function.Surjective (vertex t a) :=
  SeparationQuotient.surjective_mk.comp (ScaledVertexPseudo.equiv t a).surjective

/-- The distance of two vertices is `|a|` times the number of edges between them. -/
@[simp]
theorem dist_vertex (t : PlaneTree α) (a : ℝ) (u v : TreeVertex t) :
    dist (vertex t a u) (vertex t a v) = |a| * u.val.addressDist v.val :=
  (SeparationQuotient.dist_mk _ _).trans (ScaledVertexPseudo.dist_equiv t a u v)

/-- The distance from the root to a vertex is `|a|` times the depth of the vertex. -/
@[simp]
theorem dist_root_vertex (t : PlaneTree α) (a : ℝ) (u : TreeVertex t) :
    dist (root t a) (vertex t a u) = |a| * u.val.length := by
  simp [root_def]

/-- The distance from a vertex to the root is `|a|` times the depth of the vertex. -/
@[simp]
theorem dist_vertex_root (t : PlaneTree α) (a : ℝ) (u : TreeVertex t) :
    dist (vertex t a u) (root t a) = |a| * u.val.length := by
  rw [dist_comm, dist_root_vertex]

/-- A vertex other than the root is at distance `|a|` from its parent. -/
theorem dist_parent_vertex {t : PlaneTree α} (a : ℝ) {u : TreeVertex t} (hu : u ≠ default) :
    dist (vertex t a (t.parent u)) (vertex t a u) = |a| := by
  simp [hu]

/-- A vertex is at distance at most `|a|` from its parent. The root is its own parent. -/
theorem dist_parent_vertex_le {t : PlaneTree α} (a : ℝ) (u : TreeVertex t) :
    dist (vertex t a (t.parent u)) (vertex t a u) ≤ |a| := by
  rcases eq_or_ne u default with rfl | hu
  · simp
  · exact (dist_parent_vertex a hu).le

/-- Two vertices give the same point exactly when the edges have length `0` or the vertices are
equal. -/
theorem vertex_eq_vertex_iff {t : PlaneTree α} {a : ℝ} {u v : TreeVertex t} :
    vertex t a u = vertex t a v ↔ a = 0 ∨ u = v := by
  rw [← dist_eq_zero, dist_vertex]
  simp [Subtype.ext_iff]

/-- When the edges have a nonzero length, distinct vertices give distinct points. -/
theorem injective_vertex (t : PlaneTree α) {a : ℝ} (ha : a ≠ 0) :
    Function.Injective (vertex t a) :=
  fun _ _ h ↦ (vertex_eq_vertex_iff.1 h).resolve_left ha

/-- The childless vertices in the unit-edge realization of a plane tree. -/
def leafSet (s : PlaneTree α) : Set (ScaledTree s 1) :=
  vertex s 1 '' {v : TreeVertex s | s.degreeAt v.val = 0}

/-- Membership in the leaf set is tested by the plane outdegree. -/
@[simp] theorem vertex_mem_leafSet_iff {s : PlaneTree α} {v : TreeVertex s} :
    vertex s 1 v ∈ leafSet s ↔ s.degreeAt v.val = 0 := by
  rw [leafSet, (injective_vertex s one_ne_zero).mem_set_image]
  rfl

/-- The leaf set of every plane tree is nonempty. -/
theorem leafSet_nonempty (s : PlaneTree α) : (leafSet s).Nonempty := by
  obtain ⟨v, hv, h⟩ := s.exists_mem_vertices_length_eq_height
  exact ⟨vertex s 1 ⟨v, hv⟩, vertex_mem_leafSet_iff.mpr
    (PlaneTree.degreeAt_eq_zero_of_height_le_length h.ge)⟩

/-- With edges of length `0`, a plane tree is a point. -/
instance (t : PlaneTree α) : Subsingleton (ScaledTree t 0) :=
  ⟨(surjective_vertex t 0).forall₂.2 fun _ _ ↦ vertex_eq_vertex_iff.2 (.inl rfl)⟩

/-- A tree with one vertex is a point, whatever the edge length. -/
instance (b : α) (a : ℝ) : Subsingleton (ScaledTree (PlaneTree.leaf b) a) :=
  have : Subsingleton (TreeVertex (PlaneTree.leaf b)) :=
    Fintype.card_le_one_iff_subsingleton.1 (by simp)
  (surjective_vertex _ a).subsingleton

/-- The descent to `ScaledTree t a` of a function `f` on the vertices with `f u = f v` whenever `u`
and `v` give the same point; for `a ≠ 0` this is no condition. -/
def lift (t : PlaneTree α) (a : ℝ) {β : Type*} (f : TreeVertex t → β)
    (hf : ∀ u v, vertex t a u = vertex t a v → f u = f v) : ScaledTree t a → β :=
  SeparationQuotient.lift (fun u ↦ f ((ScaledVertexPseudo.equiv t a).symm u)) fun _ _ h ↦
    hf _ _ (SeparationQuotient.mk_eq_mk.2 h)

/-- The descent of `f` has the value `f u` at the vertex `u`. -/
@[simp]
theorem lift_vertex (t : PlaneTree α) (a : ℝ) {β : Type*} (f : TreeVertex t → β)
    (hf : ∀ u v, vertex t a u = vertex t a v → f u = f v) (u : TreeVertex t) :
    lift t a f hf (vertex t a u) = f u :=
  SeparationQuotient.lift_mk _ _

/-- The descent of `f` is the only map with the value `f u` at each vertex `u`. -/
theorem lift_unique (t : PlaneTree α) (a : ℝ) {β : Type*} (f : TreeVertex t → β)
    (hf : ∀ u v, vertex t a u = vertex t a v → f u = f v) {F : ScaledTree t a → β}
    (hF : ∀ u, F (vertex t a u) = f u) : F = lift t a f hf :=
  funext <| (surjective_vertex t a).forall.2 fun u ↦ by rw [hF, lift_vertex]

instance (t : PlaneTree α) (a : ℝ) : Finite (ScaledTree t a) :=
  Finite.of_surjective _ (surjective_vertex t a)

/-- The largest distance of a vertex to the root is `|a|` times the height of the tree. -/
@[simp]
theorem iSup_dist_root (t : PlaneTree α) (a : ℝ) : ⨆ x, dist (root t a) x = |a| * t.height := by
  obtain ⟨u, hu, h⟩ := t.exists_mem_vertices_length_eq_height
  have hmax : IsGreatest (Set.range (dist (root t a))) (|a| * t.height) := by
    refine ⟨⟨vertex t a ⟨u, hu⟩, by simp [h]⟩, Set.forall_mem_range.2 ?_⟩
    refine (surjective_vertex t a).forall.2 fun v ↦ ?_
    rw [dist_root_vertex]
    gcongr
    exact PlaneTree.length_le_height v.property
  exact hmax.isLUB.iSup_eq

/-- The diameter of the plane tree `t` with edges of length `|a|` is `|a|` times the diameter of its
graph. -/
@[simp]
theorem diam_univ (t : PlaneTree α) (a : ℝ) :
    Metric.diam (Set.univ : Set (ScaledTree t a)) = |a| * t.graph.diam := by
  apply le_antisymm
  · refine Metric.diam_le_of_forall_dist_le (by positivity) fun x _ y _ ↦ ?_
    obtain ⟨u, rfl⟩ := surjective_vertex t a x
    obtain ⟨v, rfl⟩ := surjective_vertex t a y
    rw [dist_vertex, ← PlaneTree.dist_graph]
    gcongr
    exact SimpleGraph.dist_le_diam t.ediam_graph_ne_top
  · obtain ⟨u, v, h⟩ := t.graph.exists_dist_eq_diam
    rw [← h, PlaneTree.dist_graph, ← dist_vertex]
    exact Metric.dist_le_diam_of_mem (Bornology.IsBounded.all _) (Set.mem_univ _) (Set.mem_univ _)

instance (t : PlaneTree α) (a : ℝ) : MeasurableSpace (ScaledTree t a) :=
  borel _

instance (t : PlaneTree α) (a : ℝ) : BorelSpace (ScaledTree t a) :=
  ⟨rfl⟩

/-- The law of a uniform vertex of `t`, as a probability measure on `ScaledTree t a`: the image of
the uniform probability measure on the vertices. -/
def uniformVertex (t : PlaneTree α) (a : ℝ) : ProbabilityMeasure (ScaledTree t a) :=
  ⟨(Measure.uniformOfFinset (Finset.univ : Finset (TreeVertex t))).map (vertex t a),
    inferInstance⟩

/-- The law of a uniform vertex, as a measure, is the image of the uniform measure on the
vertices. -/
@[simp]
theorem coe_uniformVertex (t : PlaneTree α) (a : ℝ) :
    (uniformVertex t a : Measure (ScaledTree t a)) =
      (Measure.uniformOfFinset (Finset.univ : Finset (TreeVertex t))).map (vertex t a) :=
  (rfl)

open scoped Classical in
/-- The probability that a uniform vertex is in `S` is the proportion of vertices in `S`. -/
theorem uniformVertex_apply (t : PlaneTree α) (a : ℝ) (S : Set (ScaledTree t a)) :
    (uniformVertex t a : Measure (ScaledTree t a)) S =
      Finset.card {u : TreeVertex t | vertex t a u ∈ S} / t.size := by
  rw [coe_uniformVertex, Measure.map_apply .of_discrete .of_discrete, Measure.uniformOfFinset_apply,
    Finset.card_univ, card_treeVertex]
  simp only [Set.mem_preimage]

end ScaledTree

end TauCeti
