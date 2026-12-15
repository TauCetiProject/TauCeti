/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Affine.Isometry
public import Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Sets.Opens
public import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Tactic.FinCases
import TauCeti.LinearAlgebra.AffineSpace.Simplex.AffineBasis
import TauCeti.MeasureTheory.Measure.Hausdorff

/-!
# Metric, topological and measure-theoretic facts about simplices

The three sides of a triangle bound all the distances between its vertices: if the vertices are
`x`, `y`, `z` and the sides `dist x y`, `dist x z`, `dist y z` are at most `δ`, then
`dist (t.points k) (t.points l) ≤ δ` for all indices `k` and `l`
(`Affine.Triangle.dist_points_le`). Bounds of this form, quantified over all pairs of vertices,
measure the size of a triangle without singling out a side.

A simplex of positive dimension whose vertices span a real normed affine space is a
full-dimensional body, and its topological interior is the open simplex: a point of the closed
simplex is an interior point iff all its barycentric coordinates are positive
(`Affine.Simplex.interior_closedInterior`). The barycentric coordinates are those of the affine
basis formed by the vertices, and the statement is the torsor form of Mathlib's
`AffineBasis.interior_convexHull`. It identifies the open cells of a simplicial mesh, defined
topologically, with Mathlib's barycentric `Affine.Simplex.interior`.

## Main results

* `Affine.Triangle.dist_points_le`: a triangle with sides at most `δ` has all distances between
  its vertices at most `δ`.
* `Affine.Simplex.interior_closedInterior`: the topological interior of a full-dimensional closed
  simplex of positive dimension is its open simplex.
* Closed facets of a simplex spanning the ambient affine space lie in the frontier of its
  topological interior; the interior of any closed simplex is bounded.
* `Affine.Simplex.frontier_interior_closedInterior`: the frontier of the topological interior of
  a closed simplex spanning the ambient affine space is the union of its closed facets.
* `Affine.Simplex.dist_points_pos`: distinct vertices of a simplex are at positive distance.
* `Affine.Simplex.hausdorffMeasure_closedInterior_lt_top`: a closed `n`-simplex has finite
  `s`-dimensional Hausdorff measure for every `s ≥ n`.
-/

public section

namespace Affine.Triangle

variable {k V P : Type*} [Ring k] [AddCommGroup V] [Module k V] [AddTorsor V P]
  [PseudoMetricSpace P]

/-- A triangle whose three sides have length at most `δ` has all distances between its vertices
at most `δ`. -/
theorem dist_points_le {t : Triangle k P} {x y z : P} (ht : t.points = ![x, y, z]) {δ : ℝ}
    (hxy : dist x y ≤ δ) (hxz : dist x z ≤ δ) (hyz : dist y z ≤ δ) (i j : Fin 3) :
    dist (t.points i) (t.points j) ≤ δ := by
  rw [ht]
  fin_cases i <;> fin_cases j <;>
    first
    | simpa using (dist_nonneg.trans hxy)
    | simpa using hxy
    | simpa using hxz
    | simpa using hyz
    | simpa [dist_comm] using hxy
    | simpa [dist_comm] using hxz
    | simpa [dist_comm] using hyz

end Affine.Triangle

namespace Affine.Simplex

open Set

variable {V P : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- The topological interior of the closed simplex spanned by an affine basis of a real normed
affine space is the open simplex. In dimension `0` the closed simplex is the whole one-point space
while the open simplex is empty, so the dimension is assumed positive. -/
theorem interior_closedInterior {n : ℕ} [NeZero n] (s : Simplex ℝ P n)
    (hs : affineSpan ℝ (range s.points) = ⊤) : interior s.closedInterior = s.interior := by
  let b := s.affineBasis hs
  have hb : ⇑b = s.points := s.coe_affineBasis hs
  have : FiniteDimensional ℝ V := b.finiteDimensional
  -- Both sets are cut out by conditions on the barycentric coordinates of `b`.
  have hcoord (I : Set ℝ) : s.setInterior I = ⋂ i, b.coord i ⁻¹' I := by
    ext x
    rw [mem_iInter, ← b.affineCombination_coord_eq_self x, hb,
      affineCombination_mem_setInterior_iff (b.sum_coord_apply_eq_one x)]
    simp_rw [mem_preimage, ← hb, b.affineCombination_coord_eq_self]
  rw [Simplex.closedInterior, Simplex.interior, hcoord, hcoord, interior_iInter_of_finite]
  simp_rw [← (isOpenMap_barycentric_coord b _).preimage_interior_eq_interior_preimage
    (continuous_barycentric_coord b _), interior_Icc]

/-- The open cell of a simplex: the topological interior of the closed simplex, as an open set. -/
def cellOpen {n : ℕ} (K : Simplex ℝ P n) : TopologicalSpace.Opens P :=
  ⟨interior K.closedInterior, isOpen_interior⟩

/-- The underlying set of the open cell. -/
@[simp]
theorem coe_cellOpen {n : ℕ} (K : Simplex ℝ P n) :
    (K.cellOpen : Set P) = interior K.closedInterior :=
  (rfl)

/-- The topological interior of a closed simplex is bounded. -/
theorem isBounded_interior_closedInterior {n : ℕ} (K : Simplex ℝ P n) :
    Bornology.IsBounded (interior K.closedInterior) :=
  K.isCompact_closedInterior.isBounded.subset interior_subset

/-- Every closed facet of a simplex spanning the ambient affine space lies in the frontier of
the topological interior of the closed simplex. -/
theorem closedInterior_faceOpposite_subset_frontier_interior_closedInterior {n : ℕ}
    (K : Simplex ℝ P (n + 1)) (hK : affineSpan ℝ (range K.points) = ⊤)
    (i : Fin (n + 2)) :
    (K.faceOpposite i).closedInterior ⊆ frontier (interior K.closedInterior) := by
  let e := (AffineIsometryEquiv.vaddConst ℝ (K.points 0)).symm
  let f := e.toAffineEquiv.toAffineMap
  have hf : Function.Injective f := e.injective
  let L := K.map f hf
  have hL : affineSpan ℝ (range L.points) = ⊤ := by
    dsimp only [L]
    rw [Simplex.map_points, range_comp]
    exact f.span_eq_top_of_surjective e.surjective hK
  have : FiniteDimensional ℝ V := (L.affineBasis hL).finiteDimensional
  have hne : (interior L.closedInterior).Nonempty := by
    rw [← L.convexHull_eq_closedInterior, interior_convexHull_nonempty_iff_affineSpan_eq_top]
    exact hL
  have hconv : Convex ℝ L.closedInterior := by
    rw [← L.convexHull_eq_closedInterior]
    exact convex_convexHull ℝ _
  have hsub : (L.faceOpposite i).closedInterior ⊆ frontier (interior L.closedInterior) := by
    rw [isOpen_interior.frontier_eq,
      hconv.closure_interior_eq_closure_of_nonempty_interior hne,
      L.isCompact_closedInterior.isClosed.closure_eq,
      L.interior_closedInterior hL, L.closedInterior_sdiff_interior]
    exact subset_iUnion (fun j ↦ (L.faceOpposite j).closedInterior) i
  apply (image_subset_image_iff e.injective).mp
  rw [← AffineIsometryEquiv.coe_toHomeomorph e]
  rw [e.toHomeomorph.image_frontier, e.toHomeomorph.image_interior]
  have hfe : ⇑f = ⇑e := by
    dsimp only [f]
    rw [AffineEquiv.coe_toAffineMap, AffineIsometryEquiv.coe_toAffineEquiv]
  rw [AffineIsometryEquiv.coe_toHomeomorph, ← hfe]
  rw [← K.closedInterior_map hf,
    ← (K.faceOpposite i).closedInterior_map hf]
  exact hsub

/-- The frontier of the topological interior of a closed simplex spanning the ambient affine space
is the union of its closed facets. -/
theorem frontier_interior_closedInterior {n : ℕ} (K : Simplex ℝ P (n + 1))
    (hK : affineSpan ℝ (range K.points) = ⊤) :
    frontier (interior K.closedInterior) = ⋃ i, (K.faceOpposite i).closedInterior := by
  refine Subset.antisymm ?_ (iUnion_subset
    (K.closedInterior_faceOpposite_subset_frontier_interior_closedInterior hK))
  rw [← K.closedInterior_sdiff_interior, ← K.interior_closedInterior hK]
  refine frontier_interior_subset.trans ?_
  rw [frontier, K.isCompact_closedInterior.isClosed.closure_eq]

omit [NormedSpace ℝ V] in
/-- Distinct vertices of a simplex are at positive distance. -/
theorem dist_points_pos {k : Type*} [Ring k] [Nontrivial k] [Module k V] {n : ℕ}
    (K : Simplex k P n) {i j : Fin (n + 1)} (hij : i ≠ j) : 0 < dist (K.points i) (K.points j) :=
  dist_pos.2 (K.independent.injective.ne hij)

section Measure

open MeasureTheory Measure
open scoped ENNReal

/-- A closed `n`-simplex in a real normed affine space has finite `s`-dimensional Hausdorff
measure for every `s ≥ n`. -/
theorem hausdorffMeasure_closedInterior_lt_top [MeasurableSpace P] [BorelSpace P] {n : ℕ}
    (K : Simplex ℝ P n) {s : ℝ} (hs : n ≤ s) : μH[s] K.closedInterior < ∞ := by
  -- The closed simplex is an isometric image of a bounded subset of the `n`-dimensional direction
  -- `W` of its affine span.
  let W := vectorSpan ℝ (range K.points)
  have hW : Module.finrank ℝ W = n := K.independent.finrank_vectorSpan (Fintype.card_fin _)
  let f : W → P := fun w ↦ (w : V) +ᵥ K.points 0
  have hf : Isometry f := Isometry.of_dist_eq fun w w' ↦ by
    simp [f, Subtype.dist_eq]
  have himage : f '' (f ⁻¹' K.closedInterior) = K.closedInterior :=
    image_preimage_eq_of_subset fun x hx ↦
      ⟨⟨x -ᵥ K.points 0, vsub_mem_vectorSpan_of_mem_affineSpan_of_mem_affineSpan
        (K.closedInterior_subset_affineSpan hx) (mem_affineSpan ℝ (mem_range_self 0))⟩,
        vsub_vadd x (K.points 0)⟩
  borelize ↥W
  have hlt := (hf.lipschitzWith.lipschitzOnWith (s := f ⁻¹' K.closedInterior)
    ).hausdorffMeasure_image_lt_top
      (hf.antilipschitzWith.isBounded_preimage K.isCompact_closedInterior.isBounded)
  rw [himage, hW] at hlt
  exact (hausdorffMeasure_mono hs _).trans_lt hlt

end Measure

end Affine.Simplex
