/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.SimplicialComplex.Glue
public import TauCeti.NumericalAnalysis.FiniteElement.Cell.Basic
public import Mathlib.Analysis.Convex.Topology
import TauCeti.Analysis.Convex.Combination
import TauCeti.Analysis.Convex.SimplicialComplex.Frontier
import TauCeti.Analysis.Convex.Measure
import TauCeti.Analysis.Convex.Topology
import TauCeti.Combinatorics.SimpleGraph.Walk.Growth
import TauCeti.LinearAlgebra.AffineSpace.Simplex.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Geometry.Euclidean.Incenter.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.MeasureTheory.Function.L2Space.Integral

/-!
# Conforming simplicial meshes

A simplicial mesh of a Euclidean domain is a finite indexed family of full-dimensional
simplices. Distinct cells have disjoint open simplices, and the intersection of any two
closed cells is the convex hull of their common vertices. Keeping the cell indices and
vertex order makes it possible to work with local coordinates and local degrees of freedom,
while the associated simplicial complex describes the underlying geometry.

In dimension zero every simplex is a single point whose open simplex is empty, so the
disjointness condition is vacuous and a zero-dimensional mesh may repeat the same cell.

We define the mesh domain, its interior, the mesh size, facet adjacency, connected stars,
shape regularity and quasi-uniformity. The frontier of a positive-dimensional mesh is covered
by closed facets contained in the frontier. The internal edges of a cell are those not contained in
the frontier; they span the space as soon as the cell has a vertex off the frontier. In positive
dimension the closed cells overlap only on null sets, so the cell decomposition gives an additive
formula for integrals over the domain; this fails in dimension zero, where repeated cells would be
counted more than once. In every dimension, `Lᵖ` bounds on the open cells with one constant give the
bound on the open mesh domain (`TauCeti.SimplicialMesh.norm_le_mul_norm_of_forall_cellOpen`), and a
function that is constant on each open cell is almost everywhere strongly measurable there
(`TauCeti.SimplicialMesh.aestronglyMeasurable_of_forall_mem_cellOpen_eq`). A point of an open
simplex lies in no other closed cell
(`TauCeti.SimplicialMesh.eq_of_mem_interior_of_mem_closedInterior`).

## References

* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*,
  3rd ed., Section 3.3, (3.3.11).
* A. Ern and J.-L. Guermond, *Finite Elements I*, Definitions 8.11, 11.2 and 22.20.
-/

public section

open Set MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti

/-- A finite indexed conforming mesh of simplices in Euclidean space. Conformity requires
intersection along a whole common face, of any dimension, rather than just matching facets. -/
@[ext]
structure SimplicialMesh (d : ℕ) where
  /-- Number of cells. -/
  numCells : ℕ
  /-- Ordered vertices of each full-dimensional cell, bundled as a simplex. -/
  cell : Fin numCells → Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d
  /-- Open simplices of distinct cells do not intersect. In dimension zero open simplices are
  empty, so this condition is vacuous. -/
  disjoint_interior : Pairwise fun i j => Disjoint (cell i).interior (cell j).interior
  /-- The closed cells intersect in the convex hull of their common vertices. -/
  conforming : ∀ i j, (cell i).closedInterior ∩ (cell j).closedInterior =
    convexHull ℝ (range (cell i).points ∩ range (cell j).points)

namespace SimplicialMesh

variable {d : ℕ} (M : SimplicialMesh d)

/-- Finite set of vertices of cell `i`. -/
noncomputable def cellVertices (i : Fin M.numCells) : Finset (EuclideanSpace ℝ (Fin d)) :=
  Finset.univ.map ⟨(M.cell i).points, (M.cell i).independent.injective⟩

@[simp]
theorem coe_cellVertices (i : Fin M.numCells) :
    (M.cellVertices i : Set (EuclideanSpace ℝ (Fin d))) = range (M.cell i).points := by
  simp [cellVertices]

@[simp]
theorem mem_cellVertices {i : Fin M.numCells} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ M.cellVertices i ↔ x ∈ range (M.cell i).points := by
  rw [← Finset.mem_coe, coe_cellVertices]

@[simp]
theorem card_cellVertices (i : Fin M.numCells) : (M.cellVertices i).card = d + 1 := by
  simp [cellVertices]

/-- The vertices of each cell of a mesh of `ℝᵈ` span the whole space. -/
theorem affineSpan_cell_eq_top (i : Fin M.numCells) :
    affineSpan ℝ (range (M.cell i).points) = ⊤ :=
  (M.cell i).affineSpan_eq_top finrank_euclideanSpace_fin

/-- The underlying complex, including all faces of the indexed cells. -/
noncomputable def toSimplicialComplex : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin d)) :=
  Geometry.SimplicialComplex.ofSimplices M.cellVertices
    (fun i => by
      have h := (M.cell i).independent.range
      rw [← M.coe_cellVertices i] at h
      exact h)
    (fun i j => by
      simp only [coe_cellVertices, Affine.Simplex.convexHull_eq_closedInterior]
      exact (M.conforming i j).le)

@[simp]
theorem mem_toSimplicialComplex_faces (s : Finset (EuclideanSpace ℝ (Fin d))) :
    s ∈ M.toSimplicialComplex.faces ↔ s.Nonempty ∧ ∃ i, s ⊆ M.cellVertices i :=
  Geometry.SimplicialComplex.mem_ofSimplices_faces

theorem finite_toSimplicialComplex_faces : M.toSimplicialComplex.faces.Finite :=
  Geometry.SimplicialComplex.finite_faces_ofSimplices

/-- The closed region covered by the mesh. -/
noncomputable def domain : Set (EuclideanSpace ℝ (Fin d)) := ⋃ i, (M.cell i).closedInterior

/-- The mesh region is the union of its closed cells. -/
theorem domain_eq_iUnion : M.domain = ⋃ i, (M.cell i).closedInterior :=
  (rfl)

@[simp]
theorem mem_domain {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ M.domain ↔ ∃ i, x ∈ (M.cell i).closedInterior := by rw [domain, mem_iUnion]

@[simp]
theorem space_toSimplicialComplex : M.toSimplicialComplex.space = M.domain := by
  simp [toSimplicialComplex, domain]

theorem closedInterior_subset_domain (i : Fin M.numCells) :
    (M.cell i).closedInterior ⊆ M.domain := by
  rw [domain]
  exact subset_iUnion (fun j : Fin M.numCells => (M.cell j).closedInterior) i

/-- A closed cell meets itself, so it belongs to its own patch of neighbouring cells. -/
theorem nonempty_closedInterior_inter_self (i : Fin M.numCells) :
    ((M.cell i).closedInterior ∩ (M.cell i).closedInterior).Nonempty := by
  rw [inter_self]
  exact (M.cell i).nonempty_closedInterior

theorem isCompact_domain : IsCompact M.domain := by
  rw [domain]
  exact isCompact_iUnion fun i => (M.cell i).isCompact_closedInterior

theorem isClosed_domain : IsClosed M.domain := M.isCompact_domain.isClosed

/-- A function continuous on each closed cell is continuous on the mesh region. -/
theorem continuousOn_domain {Y : Type*} [TopologicalSpace Y] {f : EuclideanSpace ℝ (Fin d) → Y}
    (hf : ∀ i, ContinuousOn f (M.cell i).closedInterior) : ContinuousOn f M.domain := by
  rw [domain]
  exact (locallyFinite_of_finite _).continuousOn_iUnion
    (fun i => (M.cell i).isClosed_closedInterior) hf

/-- The open domain of a mesh, excluding its exterior boundary. -/
noncomputable def domainOpens : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)) :=
  ⟨interior M.domain, isOpen_interior⟩

@[simp]
theorem coe_domainOpens :
    (M.domainOpens : Set (EuclideanSpace ℝ (Fin d))) = interior M.domain := (rfl)

/-- The open domain lies in the closed mesh region. -/
theorem domainOpens_subset_domain :
    (M.domainOpens : Set (EuclideanSpace ℝ (Fin d))) ⊆ M.domain := by
  rw [coe_domainOpens]
  exact interior_subset

theorem interior_closedInterior_subset_domainOpens (i : Fin M.numCells) :
    interior (M.cell i).closedInterior ⊆ M.domainOpens := by
  rw [coe_domainOpens]
  exact interior_mono (M.closedInterior_subset_domain i)

/-- The open mesh domain has finite measure for every measure finite on compact sets, in particular
for Lebesgue measure. -/
instance isFiniteMeasure_restrict_domainOpens {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasureOnCompacts μ] : IsFiniteMeasure (μ.restrict M.domainOpens) :=
  isFiniteMeasure_restrict.2 (ne_top_of_le_ne_top M.isCompact_domain.measure_lt_top.ne
    (measure_mono M.domainOpens_subset_domain))

/-- The open cell of each cell of a mesh lies in the open mesh domain. -/
theorem cellOpen_le_domainOpens (i : Fin M.numCells) : (M.cell i).cellOpen ≤ M.domainOpens := by
  rw [← SetLike.coe_subset_coe, Affine.Simplex.coe_cellOpen]
  exact M.interior_closedInterior_subset_domainOpens i

/-- The closed mesh region is the closure of its open domain. -/
theorem closure_domainOpens :
    closure (M.domainOpens : Set (EuclideanSpace ℝ (Fin d))) = M.domain := by
  rw [coe_domainOpens]
  refine subset_antisymm (M.isClosed_domain.closure_subset_iff.mpr interior_subset) ?_
  intro x hx
  obtain ⟨i, hi⟩ := M.mem_domain.mp hx
  have he := (M.cell i).convex_closedInterior.closure_interior_eq_closure_of_nonempty_interior
    ((M.cell i).interior_closedInterior_nonempty finrank_euclideanSpace_fin)
  rw [(M.cell i).isClosed_closedInterior.closure_eq] at he
  exact closure_mono (interior_mono (M.closedInterior_subset_domain i)) (he.symm ▸ hi)

/-- The frontier of the open mesh domain is the frontier of the closed mesh region. -/
@[simp]
theorem frontier_interior_domain : frontier (interior M.domain) = frontier M.domain := by
  have h := M.closure_domainOpens
  rw [M.coe_domainOpens] at h
  simp only [frontier, h, interior_interior, M.isClosed_domain.closure_eq]

/-- Every face of the underlying complex with exactly `d` vertices is a facet of some cell
of a positive-dimensional mesh. -/
theorem exists_eq_range_faceOpposite_points_of_mem_faces [NeZero d]
    {s : Finset (EuclideanSpace ℝ (Fin d))} (hs : s ∈ M.toSimplicialComplex.faces)
    (hc : s.card = d) :
    ∃ i : Fin M.numCells, ∃ j : Fin (d + 1),
      (s : Set _) = range ((M.cell i).faceOpposite j).points := by
  obtain ⟨-, i, hi⟩ := (M.mem_toSimplicialComplex_faces s).mp hs
  obtain ⟨j, hj⟩ := (M.cell i).exists_range_faceOpposite_points_eq_of_ncard_eq
    (M.coe_cellVertices i ▸ Finset.coe_subset.2 hi) (by simp [hc])
  exact ⟨i, j, hj.symm⟩

/-- The frontier of the region of a positive-dimensional conforming mesh is covered by the
closed facets of cells that are contained in that frontier. -/
theorem mem_frontier_domain_iff [NeZero d] {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ frontier M.domain ↔ ∃ i : Fin M.numCells, ∃ j : Fin (d + 1),
      x ∈ ((M.cell i).faceOpposite j).closedInterior ∧
      ((M.cell i).faceOpposite j).closedInterior ⊆ frontier M.domain := by
  have hreg : closure (interior M.toSimplicialComplex.space) = M.toSimplicialComplex.space := by
    rw [M.space_toSimplicialComplex]
    simpa only [M.coe_domainOpens] using M.closure_domainOpens
  have h := Geometry.SimplicialComplex.mem_frontier_space_iff (x := x)
    M.finite_toSimplicialComplex_faces hreg
  rw [M.space_toSimplicialComplex, finrank_euclideanSpace_fin] at h
  refine ⟨fun hx ↦ ?_, fun ⟨_, _, hx, hsub⟩ ↦ hsub hx⟩
  obtain ⟨s, hs, hc, hx, hsub⟩ := h.mp hx
  obtain ⟨i, j, he⟩ := M.exists_eq_range_faceOpposite_points_of_mem_faces hs hc
  rw [he, Affine.Simplex.convexHull_eq_closedInterior] at hx hsub
  exact ⟨i, j, hx, hsub⟩

/-- The vectors `pₐ - p_b` along the internal edges of a cell with vertices `pₐ`: the edges
`[pₐ, p_b]` that are not contained in the frontier of the mesh region. Both orientations of an edge
occur, and the zero vector occurs, as a degenerate edge, if some vertex is not on the frontier. -/
def internalEdgeVectors (i : Fin M.numCells) : Set (EuclideanSpace ℝ (Fin d)) :=
  {w | ∃ a b, ¬segment ℝ ((M.cell i).points a) ((M.cell i).points b) ⊆ frontier M.domain ∧
    (M.cell i).points a - (M.cell i).points b = w}

@[simp]
theorem mem_internalEdgeVectors {i : Fin M.numCells} {w : EuclideanSpace ℝ (Fin d)} :
    w ∈ M.internalEdgeVectors i ↔ ∃ a b,
      ¬segment ℝ ((M.cell i).points a) ((M.cell i).points b) ⊆ frontier M.domain ∧
        (M.cell i).points a - (M.cell i).points b = w :=
  Iff.rfl

/-- The internal edges of a cell with a vertex off the frontier of the mesh region span the
space. -/
theorem span_internalEdgeVectors_eq_top_of_notMem_frontier {i : Fin M.numCells} {a : Fin (d + 1)}
    (ha : (M.cell i).points a ∉ frontier M.domain) :
    Submodule.span ℝ (M.internalEdgeVectors i) = ⊤ := by
  have h := AffineSubspace.direction_top ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))
  rw [← M.affineSpan_cell_eq_top i, direction_affineSpan,
    vectorSpan_range_eq_span_range_vsub_right ℝ _ a] at h
  refine top_unique (h.ge.trans (Submodule.span_mono ?_))
  rintro _ ⟨b, rfl⟩
  exact ⟨b, a, fun hs ↦ ha (hs (right_mem_segment ℝ _ _)), rfl⟩

/-- Maximum of the diameters of the closed cells (zero for the empty mesh). -/
noncomputable def meshSize : ℝ := ⨆ i, Metric.diam (M.cell i).closedInterior

theorem meshSize_def : M.meshSize = ⨆ i, Metric.diam (M.cell i).closedInterior := (rfl)

theorem diam_le_meshSize (i : Fin M.numCells) :
    Metric.diam (M.cell i).closedInterior ≤ M.meshSize := by
  rw [meshSize]
  exact le_ciSup (f := fun j : Fin M.numCells => Metric.diam (M.cell j).closedInterior)
    (Set.finite_range _).bddAbove i

@[simp]
theorem meshSize_eq_zero_of_isEmpty [IsEmpty (Fin M.numCells)] : M.meshSize = 0 := by
  rw [meshSize, iSup_of_empty', Real.sSup_empty]

theorem meshSize_nonneg : 0 ≤ M.meshSize :=
  Real.iSup_nonneg fun _ => Metric.diam_nonneg

theorem meshSize_le {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i, Metric.diam (M.cell i).closedInterior ≤ r) : M.meshSize ≤ r :=
  Real.iSup_le h hr

theorem meshSize_le_iff {r : ℝ} (hr : 0 ≤ r) :
    M.meshSize ≤ r ↔ ∀ i, Metric.diam (M.cell i).closedInterior ≤ r :=
  ⟨fun h i => (M.diam_le_meshSize i).trans h, M.meshSize_le hr⟩

/-- The mesh size is at most the diameter of the open mesh domain. -/
theorem meshSize_le_diam_domainOpens :
    M.meshSize ≤ Metric.diam (M.domainOpens : Set (EuclideanSpace ℝ (Fin d))) := by
  rw [← Metric.diam_closure, M.closure_domainOpens]
  exact M.meshSize_le Metric.diam_nonneg fun i ↦
    Metric.diam_mono (M.closedInterior_subset_domain i) M.isCompact_domain.isBounded

/-- In positive dimension the mesh size vanishes only for the empty mesh, that is, when the open
mesh domain is empty. In dimension zero every cell is a point, of diameter zero. -/
theorem meshSize_eq_zero_iff [NeZero d] : M.meshSize = 0 ↔ M.domainOpens = ⊥ := by
  refine ⟨fun h ↦ ?_, fun h ↦ le_antisymm
    (by simpa [h] using M.meshSize_le_diam_domainOpens) M.meshSize_nonneg⟩
  have hempty : IsEmpty (Fin M.numCells) := ⟨fun i ↦ by
    have hpos := (M.cell i).cellDiam_pos
    rw [Affine.Simplex.cellDiam_def] at hpos
    exact (hpos.trans_le (M.diam_le_meshSize i)).ne' h⟩
  ext x
  simp [M.coe_domainOpens, M.domain_eq_iUnion]

theorem exists_diam_eq_meshSize [Nonempty (Fin M.numCells)] :
    ∃ i, Metric.diam (M.cell i).closedInterior = M.meshSize := by
  rw [meshSize]
  exact exists_eq_ciSup_of_finite

/-- Two cells share a facet if their common vertex set has exactly `d` elements. -/
def SharesFacet (i j : Fin M.numCells) : Prop :=
  (range (M.cell i).points ∩ range (M.cell j).points).ncard = d

/-- Two cells share a facet iff the set of their common vertices has exactly `d` elements. -/
theorem sharesFacet_iff_ncard_inter (i j : Fin M.numCells) :
    M.SharesFacet i j ↔ (range (M.cell i).points ∩ range (M.cell j).points).ncard = d :=
  (Iff.rfl)

theorem sharesFacet_iff_card_inter (i j : Fin M.numCells) :
    M.SharesFacet i j ↔ (M.cellVertices i ∩ M.cellVertices j).card = d := by
  classical
  rw [SharesFacet, ← M.coe_cellVertices i, ← M.coe_cellVertices j, ← Finset.coe_inter,
    Set.ncard_coe_finset]

theorem SharesFacet.symm {M : SimplicialMesh d} {i j : Fin M.numCells} (h : M.SharesFacet i j) :
    M.SharesFacet j i := by
  simpa only [SharesFacet, inter_comm] using h

theorem SharesFacet.ne {M : SimplicialMesh d} {i j : Fin M.numCells}
    (h : M.SharesFacet i j) : i ≠ j := by
  classical
  rintro rfl
  have hc := (M.sharesFacet_iff_card_inter i i).mp h
  simp at hc

@[simp]
theorem not_sharesFacet_self (i : Fin M.numCells) : ¬M.SharesFacet i i :=
  fun h => h.ne rfl

/-- The common vertices of two cells sharing a facet are the vertices of a facet of the first. -/
theorem SharesFacet.exists_range_faceOpposite_points_eq [NeZero d] {M : SimplicialMesh d}
    {i j : Fin M.numCells} (h : M.SharesFacet i j) :
    ∃ l, range ((M.cell i).faceOpposite l).points =
      range (M.cell i).points ∩ range (M.cell j).points :=
  (M.cell i).exists_range_faceOpposite_points_eq_of_ncard_eq inter_subset_left h

/-- Every star (the cells containing a fixed point) is connected by facet adjacency. -/
def HasConnectedStars : Prop :=
  ∀ x, ∀ i j, x ∈ (M.cell i).closedInterior → x ∈ (M.cell j).closedInterior →
    Relation.ReflTransGen (fun a b => M.SharesFacet a b ∧ x ∈ (M.cell a).closedInterior ∧
      x ∈ (M.cell b).closedInterior) i j

theorem hasConnectedStars_iff : M.HasConnectedStars ↔
    ∀ x, ∀ i j, x ∈ (M.cell i).closedInterior → x ∈ (M.cell j).closedInterior →
      Relation.ReflTransGen (fun a b => M.SharesFacet a b ∧ x ∈ (M.cell a).closedInterior ∧
        x ∈ (M.cell b).closedInterior) i j := (Iff.rfl)

/-- Agreement across shared facets implies agreement of cell labels throughout a connected star.
This is useful when transferring data defined cell by cell to a point on the skeleton. -/
theorem HasConnectedStars.eq_of_eq_of_sharesFacet {M : SimplicialMesh d}
    (hM : M.HasConnectedStars) {α : Type*} {x : EuclideanSpace ℝ (Fin d)}
    {f : Fin M.numCells → α}
    (hf : ∀ a b, M.SharesFacet a b → x ∈ (M.cell a).closedInterior →
      x ∈ (M.cell b).closedInterior → f a = f b)
    {i j : Fin M.numCells} (hi : x ∈ (M.cell i).closedInterior)
    (hj : x ∈ (M.cell j).closedInterior) : f i = f j := by
  have h := Relation.ReflTransGen.lift (p := Eq) f
    (fun a b hab => hf a b hab.1 hab.2.1 hab.2.2) i j (hM x i j hi hj)
  simpa only [Relation.reflTransGen_eq_self, Function.onFun] using h

open scoped Classical in
/-- **Chaining through a connected star.** Suppose that a function `f` of the cells moves by at
most `w a + w b` between two cells `a`, `b` that share a facet and contain a point `x`, with
`w ≥ 0`. In a mesh with connected stars, `f` moves between any two cells containing `x` by at most
twice the sum of `w` over the cells containing `x`. -/
theorem HasConnectedStars.dist_le_two_mul_sum {M : SimplicialMesh d}
    (hM : M.HasConnectedStars) {E : Type*} [PseudoMetricSpace E] {x : EuclideanSpace ℝ (Fin d)}
    {f : Fin M.numCells → E} {w : Fin M.numCells → ℝ} (hw : ∀ a, 0 ≤ w a)
    (hf : ∀ a b, M.SharesFacet a b → x ∈ (M.cell a).closedInterior →
      x ∈ (M.cell b).closedInterior → dist (f a) (f b) ≤ w a + w b)
    {i j : Fin M.numCells} (hi : x ∈ (M.cell i).closedInterior)
    (hj : x ∈ (M.cell j).closedInterior) :
    dist (f i) (f j) ≤ 2 * ∑ a with x ∈ (M.cell a).closedInterior, w a := by
  -- Join the cells containing `x` that share a facet, and give the other cells weight zero.
  let G : SimpleGraph (Fin M.numCells) := SimpleGraph.fromRel fun a b ↦ M.SharesFacet a b ∧
    x ∈ (M.cell a).closedInterior ∧ x ∈ (M.cell b).closedInterior
  have hreach : G.Reachable i j := (SimpleGraph.reachable_iff_reflTransGen i j).2 <|
    Relation.ReflTransGen.mono (fun a b hab ↦ (SimpleGraph.fromRel_adj _ _ _).2
      ⟨hab.1.ne, .inl hab⟩) i j (hM x i j hi hj)
  rw [Finset.sum_filter]
  refine hreach.dist_apply_le_two_mul_sum (fun a ↦ by split_ifs <;> simp [hw a]) fun a b hab ↦ ?_
  obtain ⟨-, ⟨h, ha, hb⟩ | ⟨h, hb, ha⟩⟩ := (SimpleGraph.fromRel_adj _ _ _).1 hab
  · simpa [ha, hb] using hf a b h ha hb
  · simpa [ha, hb, dist_comm, add_comm] using hf b a h hb ha

/-- A mesh with at most one cell has connected stars. -/
theorem hasConnectedStars_of_subsingleton [Subsingleton (Fin M.numCells)] :
    M.HasConnectedStars := by
  intro x i j _ _
  rw [Subsingleton.elim i j]

end SimplicialMesh

/-- A family of meshes is shape regular if every closed-cell diameter is at most `σ` times
the diameter of its inscribed ball. -/
def IsShapeRegular {d : ℕ} [NeZero d] (T : ℕ → SimplicialMesh d) (σ : ℝ) : Prop :=
  ∀ n i, Metric.diam ((T n).cell i).closedInterior ≤ σ * (2 * ((T n).cell i).inradius)

theorem isShapeRegular_iff {d : ℕ} [NeZero d] {T : ℕ → SimplicialMesh d} {σ : ℝ} :
    IsShapeRegular T σ ↔
      ∀ n i, Metric.diam ((T n).cell i).closedInterior ≤ σ * (2 * ((T n).cell i).inradius) :=
  (Iff.rfl)

/-- A single mesh, as a constant family, is shape regular with bound `σ` if and only if
`h_K ≤ σ ρ_K` on each of its cells. -/
@[simp]
theorem isShapeRegular_const_iff {d : ℕ} [NeZero d] {M : SimplicialMesh d} {σ : ℝ} :
    IsShapeRegular (fun _ ↦ M) σ ↔ ∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball := by
  simp only [isShapeRegular_iff, Affine.Simplex.cellDiam_def, Affine.Simplex.cellInball_def,
    forall_const]

theorem IsShapeRegular.mono {d : ℕ} [NeZero d] {T : ℕ → SimplicialMesh d} {σ σ' : ℝ}
    (h : IsShapeRegular T σ) (hle : σ ≤ σ') : IsShapeRegular T σ' := by
  intro n i
  exact (h n i).trans (mul_le_mul_of_nonneg_right hle (mul_nonneg (by norm_num)
    ((T n).cell i).inradius_pos.le))

/-- A family of meshes is quasi-uniform if the mesh size is at most `τ` times the diameter
of each cell. -/
def IsQuasiUniform {d : ℕ} (T : ℕ → SimplicialMesh d) (τ : ℝ) : Prop :=
  ∀ n i, (T n).meshSize ≤ τ * Metric.diam ((T n).cell i).closedInterior

theorem isQuasiUniform_iff {d : ℕ} {T : ℕ → SimplicialMesh d} {τ : ℝ} :
    IsQuasiUniform T τ ↔ ∀ n i, (T n).meshSize ≤ τ * Metric.diam ((T n).cell i).closedInterior :=
  (Iff.rfl)

theorem IsQuasiUniform.mono {d : ℕ} {T : ℕ → SimplicialMesh d} {τ τ' : ℝ}
    (h : IsQuasiUniform T τ) (hle : τ ≤ τ') : IsQuasiUniform T τ' :=
  fun n i => (h n i).trans (mul_le_mul_of_nonneg_right hle Metric.diam_nonneg)

/-- In a quasi-uniform family, all cell diameters in each mesh are comparable. -/
theorem IsQuasiUniform.diam_le_mul_diam {d : ℕ} {T : ℕ → SimplicialMesh d} {τ : ℝ}
    (h : IsQuasiUniform T τ) (n : ℕ) (i j : Fin (T n).numCells) :
    Metric.diam ((T n).cell i).closedInterior ≤ τ * Metric.diam ((T n).cell j).closedInterior :=
  ((T n).diam_le_meshSize i).trans (h n j)

/-- In a quasi-uniform family, the reciprocal of each cell diameter is bounded by the
reciprocal mesh size times the absolute value of the quasi-uniformity parameter. -/
theorem IsQuasiUniform.inv_diam_le_mul_inv_meshSize {d : ℕ} {T : ℕ → SimplicialMesh d} {τ : ℝ}
    (h : IsQuasiUniform T τ) (n : ℕ) (i : Fin (T n).numCells) :
    (Metric.diam ((T n).cell i).closedInterior)⁻¹ ≤ |τ| * (T n).meshSize⁻¹ := by
  by_cases hd : 0 < Metric.diam ((T n).cell i).closedInterior
  · have hh := hd.trans_le ((T n).diam_le_meshSize i)
    have hcomp := h.mono (le_abs_self τ) n i
    field_simp
    simpa only [mul_comm] using hcomp
  · rw [le_antisymm (le_of_not_gt hd) Metric.diam_nonneg, inv_zero]
    positivity [(T n).meshSize_nonneg]

namespace SimplicialMesh

variable {d : ℕ} [NeZero d] (M : SimplicialMesh d)

/-- Distinct cells have disjoint open cells, the topological interiors of the closed cells. -/
theorem disjoint_interior_closedInterior {i j : Fin M.numCells} (h : i ≠ j) :
    Disjoint (interior (M.cell i).closedInterior) (interior (M.cell j).closedInterior) := by
  rw [(M.cell i).interior_closedInterior (M.affineSpan_cell_eq_top i),
    (M.cell j).interior_closedInterior (M.affineSpan_cell_eq_top j)]
  exact M.disjoint_interior h

/-- A cell whose vertices are vertices of the cell `j` is the cell `j`. -/
theorem eq_of_range_points_subset {i j : Fin M.numCells}
    (h : range (M.cell i).points ⊆ range (M.cell j).points) : i = j := by
  by_contra hij
  have hK : (M.cell i).closedInterior ⊆ (M.cell j).closedInterior := by
    simpa only [Affine.Simplex.convexHull_eq_closedInterior] using convexHull_mono (𝕜 := ℝ) h
  exact ((M.cell i).interior_closedInterior_nonempty finrank_euclideanSpace_fin).ne_empty
    ((M.disjoint_interior_closedInterior hij).eq_bot_of_le (interior_mono hK))

/-- Two distinct cells meet inside a facet of the first: they cannot have all vertices in common,
since their open cells are disjoint. -/
theorem exists_closedInterior_inter_subset_faceOpposite {i j : Fin M.numCells} (hij : i ≠ j) :
    ∃ a, (M.cell i).closedInterior ∩ (M.cell j).closedInterior ⊆
      ((M.cell i).faceOpposite a).closedInterior := by
  obtain ⟨a, ha⟩ : ∃ a, (M.cell i).points a ∉ range (M.cell j).points := by
    by_contra! h
    exact hij (M.eq_of_range_points_subset (range_subset_iff.2 h))
  refine ⟨a, ?_⟩
  rw [M.conforming, ← Affine.Simplex.convexHull_eq_closedInterior,
    Affine.Simplex.range_faceOpposite_points]
  refine convexHull_mono ?_
  rintro _ ⟨⟨b, rfl⟩, hb⟩
  exact mem_image_of_mem _ fun hba ↦ ha (hba ▸ hb)

omit [NeZero d] in
/-- A cell containing a point in its open simplex is the only cell whose closed simplex contains
that point. -/
theorem eq_of_mem_interior_of_mem_closedInterior {M : SimplicialMesh d}
    {x : EuclideanSpace ℝ (Fin d)} {i j : Fin M.numCells} (hi : x ∈ (M.cell i).interior)
    (hj : x ∈ (M.cell j).closedInterior) : i = j := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp at hi
  have : NeZero d := ⟨hd⟩
  by_contra hij
  rw [← (M.cell i).interior_closedInterior (M.affineSpan_cell_eq_top i)] at hi
  rw [← (M.cell j).closure_cellOpen ((M.cell j).cellOpen_nonempty (M.affineSpan_cell_eq_top j)),
    Affine.Simplex.coe_cellOpen] at hj
  exact disjoint_left.1 ((M.disjoint_interior_closedInterior hij).closure_right isOpen_interior)
    hi hj

/-- Distinct closed cells overlap only on a null set for Lebesgue measure. -/
theorem pairwise_aedisjoint_closedInterior :
    Pairwise fun i j => AEDisjoint (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (M.cell i).closedInterior (M.cell j).closedInterior :=
  fun i j hij => (M.disjoint_interior hij).aedisjoint.congr
    (M.cell i).interior_ae_eq_closedInterior.symm (M.cell j).interior_ae_eq_closedInterior.symm

/-- Lebesgue measure on the mesh region is the sum of the restricted cell measures. -/
theorem restrict_domain :
    (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict M.domain =
      Measure.sum (fun i => volume.restrict (M.cell i).closedInterior) := by
  rw [domain]
  exact Measure.restrict_iUnion_ae M.pairwise_aedisjoint_closedInterior
    (fun i => (M.cell i).isClosed_closedInterior.measurableSet.nullMeasurableSet)

omit [NeZero d] in
/-- Removing the mesh boundary does not change its restricted Lebesgue measure. -/
theorem restrict_domainOpens :
    (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict M.domainOpens =
      volume.restrict M.domain := by
  apply Measure.restrict_congr_set
  rw [coe_domainOpens, ae_eq_set]
  refine ⟨by simp [sdiff_eq_empty.mpr interior_subset], ?_⟩
  have hsub : M.domain \ interior M.domain ⊆ ⋃ i, frontier (M.cell i).closedInterior := by
    intro x hx
    obtain ⟨i, hi⟩ := M.mem_domain.mp hx.1
    refine mem_iUnion.mpr ⟨i, subset_closure hi, ?_⟩
    exact fun h => hx.2 (interior_mono (M.closedInterior_subset_domain i) h)
  refine measure_mono_null hsub (measure_iUnion_null fun i => ?_)
  exact (M.cell i).convex_closedInterior.addHaar_frontier volume

omit [NeZero d] in
/-- Lebesgue measure on a closed cell is at most Lebesgue measure on the open mesh domain, since the
boundary of the cell is a null set. -/
theorem restrict_closedInterior_le (i : Fin M.numCells) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (M.cell i).closedInterior ≤
      volume.restrict M.domainOpens := by
  rw [M.restrict_domainOpens]
  exact Measure.restrict_mono_set _ (M.closedInterior_subset_domain i)

omit [NeZero d] in
/-- A function is integrable on the mesh region iff it is integrable on every closed cell. -/
@[simp]
theorem integrableOn_domain_iff {F : Type*} [NormedAddCommGroup F]
    {f : EuclideanSpace ℝ (Fin d) → F} {μ : Measure (EuclideanSpace ℝ (Fin d))} :
    IntegrableOn f M.domain μ ↔ ∀ i, IntegrableOn f (M.cell i).closedInterior μ := by
  rw [domain_eq_iUnion, integrableOn_finite_iUnion]

omit [NeZero d] in
/-- An almost-everywhere statement on the mesh domain is equivalent to the corresponding
statements on all closed cells. -/
theorem ae_restrict_domainOpens_iff {s : EuclideanSpace ℝ (Fin d) → Prop} :
    (∀ᵐ x ∂volume.restrict M.domainOpens, s x) ↔
      ∀ i, ∀ᵐ x ∂volume.restrict (M.cell i).closedInterior, s x := by
  rw [M.restrict_domainOpens, M.domain_eq_iUnion]
  exact ae_restrict_iUnion_iff _ _

omit [NeZero d] in
/-- A function that is constant on every open cell of a mesh is almost everywhere strongly
measurable on the open mesh domain. -/
theorem aestronglyMeasurable_of_forall_mem_cellOpen_eq {β : Type*} [TopologicalSpace β]
    {g : EuclideanSpace ℝ (Fin d) → β} {c : Fin M.numCells → β}
    (hg : ∀ i, ∀ x ∈ (M.cell i).cellOpen, g x = c i) :
    AEStronglyMeasurable g
      (volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin d)))) := by
  classical
  -- Almost everywhere `g x` is a function of the set of open cells containing `x`.
  let idx (x : EuclideanSpace ℝ (Fin d)) : Set (Fin M.numCells) := {i | x ∈ (M.cell i).cellOpen}
  have hidx : Measurable idx :=
    measurable_set_iff.2 fun i ↦ (M.cell i).cellOpen.isOpen.measurableSet.mem
  let φ (s : Set (Fin M.numCells)) : β := if h : s.Nonempty then c h.some else g 0
  refine ⟨φ ∘ idx, StronglyMeasurable.of_discrete.comp_measurable hidx,
    M.ae_restrict_domainOpens_iff.2 fun i ↦ ?_⟩
  rw [(M.cell i).convex_closedInterior.restrict_eq_restrict_interior volume,
    ← Affine.Simplex.coe_cellOpen]
  filter_upwards [ae_restrict_mem (M.cell i).cellOpen.isOpen.measurableSet] with x hx
  have h : (idx x).Nonempty := ⟨i, hx⟩
  simp only [Function.comp_apply, φ, dite_eq_left h]
  exact hg _ x h.some_mem

/-- In positive dimension, the integral of an integrable function over the mesh region is the sum
of its integrals over the closed cells. -/
theorem setIntegral_domain_eq_sum {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : IntegrableOn f M.domain) :
    ∫ x in M.domain, f x = ∑ i, ∫ x in (M.cell i).closedInterior, f x := by
  rw [IntegrableOn, M.restrict_domain] at hf
  rw [M.restrict_domain, integral_sum_measure hf, tsum_fintype]

/-- In positive dimension, the integral over the open mesh domain is the sum of the integrals over
the closed cells. -/
theorem setIntegral_domainOpens_eq_sum {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : IntegrableOn f M.domainOpens) :
    ∫ x in M.domainOpens, f x = ∑ i, ∫ x in (M.cell i).closedInterior, f x := by
  rw [IntegrableOn, M.restrict_domainOpens] at hf
  rw [M.restrict_domainOpens, M.setIntegral_domain_eq_sum hf]

open scoped RealInnerProductSpace in
/-- Compute an L² pairing using any representatives on the individual cells. -/
theorem inner_eq_sum_setIntegral_mul
    {f g : Lp ℝ 2 (volume.restrict M.domainOpens)}
    {u v : Fin M.numCells → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i, ⇑f =ᵐ[volume.restrict (M.cell i).closedInterior] u i)
    (hg : ∀ i, ⇑g =ᵐ[volume.restrict (M.cell i).closedInterior] v i) :
    ⟪f, g⟫ = ∑ i, ∫ x in (M.cell i).closedInterior, u i x * v i x := by
  have hint : Integrable (fun x ↦ f x * g x) (volume.restrict M.domainOpens) :=
    (Lp.memLp f).integrable_mul (Lp.memLp g)
  rw [L2.inner_eq_integral_mul (Filter.EventuallyEq.refl _ _)]
  rw [M.setIntegral_domainOpens_eq_sum hint]
  exact Finset.sum_congr rfl fun i _ ↦ integral_congr_ae ((hf i).mul (hg i))

/-- In positive dimension, integrating a nonnegative function on the mesh region amounts to
summing its integrals on the closed cells, with shared faces counted only up to null sets. -/
theorem lintegral_domain_eq_sum (f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) :
    ∫⁻ x in M.domain, f x = ∑ i, ∫⁻ x in (M.cell i).closedInterior, f x := by
  rw [M.restrict_domain, lintegral_sum_measure, tsum_fintype]

omit [NeZero d] in
/-- Bounds between two `Lᵖ` classes on the open cells of a mesh, with one constant, give the bound
on the open mesh domain. -/
theorem norm_le_mul_norm_of_forall_cellOpen {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {p : ℝ≥0∞}
    {f : Lp E p (volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin d))))}
    {g : Lp F p (volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin d))))} {c : ℝ}
    (hc : 0 ≤ c)
    (h : ∀ i, eLpNorm f p (volume.restrict ((M.cell i).cellOpen : Set _)) ≤
      ENNReal.ofReal c * eLpNorm g p (volume.restrict ((M.cell i).cellOpen : Set _))) :
    ‖f‖ ≤ c * ‖g‖ := by
  lift c to ℝ≥0 using hc
  simp only [ENNReal.ofReal_coe_nnreal] at h
  refine Lp.norm_le_mul_norm_of_eLpNorm_le .rfl .rfl ?_
  rcases eq_or_ne d 0 with rfl | hd
  · -- In dimension zero the space is a point, so the domain is empty or equal to each open cell.
    rcases isEmpty_or_nonempty (Fin M.numCells) with hM | ⟨⟨i⟩⟩
    · have hempty : (M.domainOpens : Set (EuclideanSpace ℝ (Fin 0))) = ∅ := by
        rw [coe_domainOpens, domain_eq_iUnion, iUnion_of_empty, interior_empty]
      simp [hempty]
    · have hcell : ((M.cell i).cellOpen : Set (EuclideanSpace ℝ (Fin 0))) = M.domainOpens :=
        (Subsingleton.eq_univ_of_nonempty
          ((M.cell i).cellOpen_nonempty (M.affineSpan_cell_eq_top i))).trans
        (Subsingleton.eq_univ_of_nonempty (((M.cell i).cellOpen_nonempty
          (M.affineSpan_cell_eq_top i)).mono (M.cellOpen_le_domainOpens i))).symm
      simpa only [hcell] using h i
  have : NeZero d := ⟨hd⟩
  have hm := M.restrict_domainOpens.trans M.restrict_domain
  -- Rewrite only the measure of each seminorm, keeping the representatives fixed.
  simp only [hm]
  refine eLpNorm_sum_measure_le_mul_of_forall_le _ fun i => ?_
  rw [(M.cell i).convex_closedInterior.restrict_eq_restrict_interior volume,
    ← (M.cell i).coe_cellOpen]
  exact h i

end SimplicialMesh

end TauCeti
