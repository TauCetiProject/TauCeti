/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Euclidean.Volume.Measure
public import TauCeti.NumericalAnalysis.FiniteElement.Mesh
import TauCeti.Analysis.Convex.Combination
import TauCeti.Analysis.Convex.Topology
import TauCeti.Analysis.Normed.Affine.Generic
import TauCeti.Analysis.Normed.Affine.Simplex
import TauCeti.Geometry.Euclidean.Volume.Simplex
import TauCeti.LinearAlgebra.AffineSpace.Basis
import TauCeti.LinearAlgebra.AffineSpace.Simplex.Basic
import TauCeti.Topology.Algebra.Affine.Segment
import TauCeti.Topology.Frontier

/-!
# Boundary facets of a simplicial mesh

A facet of a cell of a conforming simplicial mesh of `ℝᵈ`, `d ≥ 1`, is a *boundary facet*
(`TauCeti.SimplicialMesh.IsBoundaryFacet`) if no other cell has all of its vertices. This file
proves that the frontier of the mesh region is exactly the union of the closed boundary facets
(`TauCeti.SimplicialMesh.frontier_domain_eq_iUnion`).

That a closed boundary facet lies in the frontier
(`TauCeti.SimplicialMesh.IsBoundaryFacet.closedInterior_subset_frontier`) is local: by
conformity, a cell containing a point of the relative interior of a facet has all vertices of
that facet, so near such a point of a boundary facet the mesh region is the single cell, and the
point is on its boundary. The converse
(`TauCeti.SimplicialMesh.exists_isBoundaryFacet_of_mem_frontier`) is proved by a segment argument.
A cell sharing a facet with another lies, near a point of the relative interior of that facet, on
the other side of the facet's hyperplane, so such a point is an interior point of the union of the
two cells. Now let `x` be a frontier point and `i` a cell containing it, and consider the union `S`
of the cells joined to `i` by a chain of cells containing `x`, consecutive ones sharing a facet. A
segment from a point outside the region to an interior point of `i`, both near `x`, enters `S` at a
frontier point of `S`. If the segment avoids the faces of codimension two, the entry point lies in
the relative interior of a facet of a cell of `S`. This facet contains `x`, and it is a boundary
facet, since the cell across a shared facet would also belong to `S`. So every cell containing `x`
is joined in this way to a cell with a boundary facet through `x`
(`TauCeti.SimplicialMesh.exists_reflTransGen_isBoundaryFacet_of_mem_frontier`), whether or not the
stars of the mesh are connected.

Consequently a facet that is not a boundary facet lies in the open mesh domain up to a null set of
the `(d - 1)`-dimensional Hausdorff measure
(`TauCeti.SimplicialMesh.ae_mem_domainOpens_of_not_isBoundaryFacet`).

The same local description of a shared facet shows that two cells sharing a facet meet in the
closure of the points of their intersection that are interior to the mesh region
(`TauCeti.SimplicialMesh.SharesFacet.closedInterior_inter_subset_closure`). Hence functions into a
Hausdorff space, continuous on the two closed cells, that agree inside the region agree on the whole
intersection. The intersection is a closed facet of each cell
(`TauCeti.SimplicialMesh.SharesFacet.exists_closedInterior_faceOpposite_eq`); conversely, two cells
meeting exactly in a closed facet share a facet
(`TauCeti.SimplicialMesh.sharesFacet_of_closedInterior_faceOpposite_eq`). The points of the
intersection outside the open region lie on faces of codimension two, a set that is null for the
`(d - 1)`-dimensional Hausdorff measure
(`TauCeti.SimplicialMesh.SharesFacet.euclideanHausdorffMeasure_inter_sdiff_eq_zero`).
So statements about Sobolev functions on the open region, such as the agreement of the traces from
the two sides, hold almost everywhere on the whole common facet.

The frontier of the mesh region is where zero boundary values of the discrete spaces of a
conforming Galerkin method are imposed. Its description by boundary facets lets them be imposed
and tested facet by facet, for instance through the traces of Sobolev functions on the facets of
a cell.

## References

* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Springer, 2008, Section 3.3, (3.3.11).
* A. Ern and J.-L. Guermond, *Finite Elements I: Approximation and Interpolation*, Springer,
  2021, Definition 8.11.
-/

public section

open MeasureTheory Set Module Filter Topology

namespace TauCeti

namespace SimplicialMesh

variable {d : ℕ} (M : SimplicialMesh d)

/-! ### Barycentric coordinates of the cells -/

/-- The barycentric coordinates of the cell `i`. -/
private noncomputable abbrev bc (i : Fin M.numCells) :
    AffineBasis (Fin (d + 1)) ℝ (EuclideanSpace ℝ (Fin d)) :=
  (M.cell i).affineBasis (M.affineSpan_cell_eq_top i)

private theorem coe_bc (i : Fin M.numCells) : ⇑(M.bc i) = (M.cell i).points :=
  (M.cell i).coe_affineBasis (M.affineSpan_cell_eq_top i)

private theorem bc_apply (i : Fin M.numCells) (l : Fin (d + 1)) :
    M.bc i l = (M.cell i).points l :=
  congrFun (M.coe_bc i) l

private theorem bc_points (i : Fin M.numCells) (l m : Fin (d + 1)) :
    (M.bc i).coord l ((M.cell i).points m) = if l = m then 1 else 0 := by
  rw [← M.bc_apply]
  exact (M.bc i).coord_apply l m

private theorem mem_cell_iff {i : Fin M.numCells} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ (M.cell i).closedInterior ↔ ∀ l, 0 ≤ (M.bc i).coord l x :=
  (M.cell i).mem_closedInterior_iff_coord_nonneg (M.affineSpan_cell_eq_top i)

private theorem mem_facet_iff [NeZero d] {i : Fin M.numCells} {j : Fin (d + 1)}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ ((M.cell i).faceOpposite j).closedInterior ↔
      (∀ l, 0 ≤ (M.bc i).coord l x) ∧ (M.bc i).coord j x = 0 :=
  (M.cell i).mem_closedInterior_faceOpposite_iff_coord (M.affineSpan_cell_eq_top i) j

private theorem isOpen_setOf_coord_pos (i : Fin M.numCells) (j : Fin (d + 1)) :
    IsOpen {y | ∀ l, l ≠ j → 0 < (M.bc i).coord l y} := by
  simp only [ofPred_forall]
  exact isOpen_iInter_of_finite fun l => isOpen_iInter_of_finite fun _ =>
    isOpen_lt continuous_const ((M.bc i).coord l).continuous_of_finiteDimensional

/-- If a point common to two cells has a positive barycentric coordinate in the first cell, the
corresponding vertex is a vertex of the second: by conformity the point is a convex combination
of common vertices. -/
private theorem points_mem_range_of_coord_pos {i i' : Fin M.numCells}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ (M.cell i).closedInterior)
    (hx' : x ∈ (M.cell i').closedInterior) {l : Fin (d + 1)} (hl : 0 < (M.bc i).coord l x) :
    (M.cell i).points l ∈ range (M.cell i').points := by
  by_contra h
  have hsub : range (M.cell i).points ∩ range (M.cell i').points ⊆ (M.bc i).coord l ⁻¹' {0} := by
    rintro _ ⟨⟨m, rfl⟩, hm⟩
    have hlm : l ≠ m := by
      rintro rfl
      exact h hm
    simp [M.bc_points, hlm]
  have hconv := convexHull_min hsub ((convex_singleton (0 : ℝ)).affine_preimage ((M.bc i).coord l))
  have hmem : x ∈ convexHull ℝ (range (M.cell i).points ∩ range (M.cell i').points) := by
    rw [← M.conforming]
    exact ⟨hx, hx'⟩
  exact hl.ne' (hconv hmem)

/-- A vertex of one cell lying in another closed cell is a vertex of the latter: by conformity it
is a convex combination of the common vertices of the two cells. -/
theorem points_mem_range_of_mem_closedInterior {i j : Fin M.numCells} {m : Fin (d + 1)}
    (h : (M.cell i).points m ∈ (M.cell j).closedInterior) :
    (M.cell i).points m ∈ range (M.cell j).points :=
  M.points_mem_range_of_coord_pos ((M.cell i).point_mem_closedInterior m) h
    (by rw [M.bc_points, ite_eq_left rfl]; exact one_pos)

private theorem mem_cell_of_coord {i : Fin M.numCells} {j : Fin (d + 1)}
    {x : EuclideanSpace ℝ (Fin d)} (hxj : (M.bc i).coord j x = 0)
    (hx : ∀ l, l ≠ j → 0 < (M.bc i).coord l x) : x ∈ (M.cell i).closedInterior :=
  M.mem_cell_iff.mpr fun l => by
    by_cases hl : l = j
    · rw [hl, hxj]
    · exact (hx l hl).le

variable [NeZero d]

/-- The facet of the cell `i` opposite its vertex `j` is a *boundary facet* if no other cell of
the mesh has all of its vertices. -/
def IsBoundaryFacet (i : Fin M.numCells) (j : Fin (d + 1)) : Prop :=
  ∀ i', i' ≠ i → ¬range ((M.cell i).faceOpposite j).points ⊆ range (M.cell i').points

theorem isBoundaryFacet_iff {i : Fin M.numCells} {j : Fin (d + 1)} :
    M.IsBoundaryFacet i j ↔
      ∀ i', i' ≠ i → ¬range ((M.cell i).faceOpposite j).points ⊆ range (M.cell i').points :=
  Iff.rfl

/-- A cell contains the closed facet of another cell iff it has all the vertices of that facet. -/
theorem closedInterior_faceOpposite_subset_iff {i i' : Fin M.numCells} {j : Fin (d + 1)} :
    ((M.cell i).faceOpposite j).closedInterior ⊆ (M.cell i').closedInterior ↔
      range ((M.cell i).faceOpposite j).points ⊆ range (M.cell i').points := by
  rw [← Affine.Simplex.convexHull_eq_closedInterior]
  refine ⟨fun h x hx => ?_, fun h => ?_⟩
  · have hxi' := h (subset_convexHull ℝ _ hx)
    rw [Affine.Simplex.range_faceOpposite_points] at hx
    obtain ⟨m, -, rfl⟩ := hx
    exact M.points_mem_range_of_mem_closedInterior hxi'
  · rw [← Affine.Simplex.convexHull_eq_closedInterior]
    exact convexHull_mono h

private theorem mem_interior_cell_iff {i : Fin M.numCells} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ interior (M.cell i).closedInterior ↔ ∀ l, 0 < (M.bc i).coord l x := by
  rw [(M.cell i).interior_closedInterior (M.affineSpan_cell_eq_top i)]
  exact (M.cell i).mem_interior_iff_coord_pos (M.affineSpan_cell_eq_top i)

/-! ### Points of the relative interior of a facet -/

/-- A point of the relative interior of a boundary facet lies in the frontier of the mesh region:
near it the region is the single cell. -/
private theorem mem_frontier_of_isBoundaryFacet {i : Fin M.numCells} {j : Fin (d + 1)}
    (hb : M.IsBoundaryFacet i j) {w : EuclideanSpace ℝ (Fin d)} (hwj : (M.bc i).coord j w = 0)
    (hw : ∀ l, l ≠ j → 0 < (M.bc i).coord l w) : w ∈ frontier M.domain := by
  have hwi := M.mem_cell_of_coord hwj hw
  rw [M.isClosed_domain.frontier_eq]
  refine ⟨M.closedInterior_subset_domain i hwi, fun hint => ?_⟩
  -- No other cell contains `w`.
  set C := ⋃ i' ∈ {i' | i' ≠ i}, (M.cell i').closedInterior
  have hwC : w ∉ C := by
    simp only [C, mem_iUnion]
    rintro ⟨i', hi', hwi'⟩
    refine hb i' hi' ?_
    rw [Affine.Simplex.range_faceOpposite_points]
    rintro _ ⟨l, hl, rfl⟩
    exact M.points_mem_range_of_coord_pos hwi hwi' (hw l hl)
  have hC : IsClosed C :=
    (toFinite _).isClosed_biUnion fun i' _ => (M.cell i').isClosed_closedInterior
  -- Near `w` the mesh region is the cell `i`, so `w` is an interior point of that cell.
  have hsub : interior M.domain ∩ Cᶜ ⊆ (M.cell i).closedInterior := by
    rintro y ⟨hy, hyC⟩
    obtain ⟨i'', hi''⟩ := M.mem_domain.mp (interior_subset hy)
    by_cases h : i'' = i
    · rwa [← h]
    · exact absurd (mem_biUnion (show i'' ∈ {i' | i' ≠ i} from h) hi'') hyC
  have hwint : w ∈ interior (M.cell i).closedInterior :=
    interior_maximal hsub (isOpen_interior.inter hC.isOpen_compl) ⟨hint, hwC⟩
  exact (M.mem_interior_cell_iff.mp hwint j).ne' hwj

/-- If a point of the relative interior of the facet of the cell `i` opposite `j` lies in another
cell `i'`, then `i'` lies in the half-space where the `j`-th coordinate of `i` is nonpositive:
otherwise the interiors of the two cells would meet near that point. -/
private theorem coord_nonpos_of_mem_cell {i i' : Fin M.numCells} {j : Fin (d + 1)}
    (hi : i' ≠ i) {w : EuclideanSpace ℝ (Fin d)} (hwj : (M.bc i).coord j w = 0)
    (hw : ∀ l, l ≠ j → 0 < (M.bc i).coord l w) (hwi' : w ∈ (M.cell i').closedInterior)
    {q₀ : EuclideanSpace ℝ (Fin d)} (hq₀ : q₀ ∈ (M.cell i').closedInterior) :
    (M.bc i).coord j q₀ ≤ 0 := by
  set f := (M.bc i).coord j
  by_contra! hpos
  -- Some interior point `q` of `i'` has `f q > 0`.
  have hcl : q₀ ∈ closure (interior (M.cell i').closedInterior) := by
    rw [(M.cell i').convex_closedInterior.closure_interior_eq_closure_of_nonempty_interior
      ((M.cell i').interior_closedInterior_nonempty finrank_euclideanSpace_fin),
      (M.cell i').isClosed_closedInterior.closure_eq]
    exact hq₀
  obtain ⟨q, hfq, hq⟩ := mem_closure_iff.mp hcl {y | 0 < f y}
    (isOpen_lt continuous_const f.continuous_of_finiteDimensional) hpos
  -- The points of the segment from `w` to `q` close to `w` are interior points of both cells.
  have hlim : Tendsto (fun ε : ℝ => AffineMap.lineMap w q ε) (𝓝[>] 0) (𝓝 w) :=
    (AffineMap.tendsto_lineMap_zero w q).mono_left nhdsWithin_le_nhds
  obtain ⟨ε, hεV, hε⟩ := ((hlim.eventually ((M.isOpen_setOf_coord_pos i j).mem_nhds hw)).and
    (Ioo_mem_nhdsGT one_pos)).exists
  have hr' : AffineMap.lineMap w q ε ∈ interior (M.cell i').closedInterior := by
    rw [AffineMap.lineMap_apply_module w q ε]
    exact (M.cell i').convex_closedInterior.combo_self_interior_mem_interior hwi' hq
      (by linarith [hε.2]) hε.1 (by ring)
  have hr : AffineMap.lineMap w q ε ∈ interior (M.cell i).closedInterior := by
    refine M.mem_interior_cell_iff.mpr fun l => ?_
    by_cases hl : l = j
    · rw [hl, AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring, hwj]
      have : 0 < ε * f q := mul_pos hε.1 hfq
      linarith
    · exact hεV l hl
  exact disjoint_left.mp (M.disjoint_interior_closedInterior hi) hr' hr

/-- A point of the relative interior of a facet that the cell `i` shares with another cell is an
interior point of the union of the two cells: the other cell lies on the other side of the facet. -/
private theorem mem_interior_union_of_shared {i i' : Fin M.numCells} {j : Fin (d + 1)}
    (hi : i' ≠ i) (hF : range ((M.cell i).faceOpposite j).points ⊆ range (M.cell i').points)
    {w : EuclideanSpace ℝ (Fin d)} (hwj : (M.bc i).coord j w = 0)
    (hw : ∀ l, l ≠ j → 0 < (M.bc i).coord l w) :
    w ∈ interior ((M.cell i).closedInterior ∪ (M.cell i').closedInterior) := by
  set f := (M.bc i).coord j
  have hwi := M.mem_cell_of_coord hwj hw
  have hwi' : w ∈ (M.cell i').closedInterior :=
    M.closedInterior_faceOpposite_subset_iff.2 hF (M.mem_facet_iff.mpr ⟨M.mem_cell_iff.mp hwi, hwj⟩)
  have hFi' : ∀ l, l ≠ j → (M.cell i).points l ∈ (M.cell i').closedInterior := fun l hl => by
    obtain ⟨m, hm⟩ := hF (by rw [Affine.Simplex.range_faceOpposite_points]; exact ⟨l, hl, rfl⟩)
    rw [← hm]
    exact (M.cell i').point_mem_closedInterior m
  -- The cell `i'` lies in the half-space `f ≤ 0`.
  have hle : ∀ q ∈ (M.cell i').closedInterior, f q ≤ 0 :=
    fun q hq => M.coord_nonpos_of_mem_cell hi hwj hw hwi' hq
  -- Some vertex `v` of `i'` lies strictly on the other side, since the vertices of `i'` span.
  obtain ⟨m, hfv⟩ : ∃ m, f ((M.cell i').points m) < 0 := by
    by_contra! h
    have hspan : range (M.cell i').points ⊆
        affineSpan ℝ (range ((M.cell i).faceOpposite j).points) := by
      rintro _ ⟨m, rfl⟩
      rw [SetLike.mem_coe, (M.cell i).mem_affineSpan_faceOpposite_iff (M.affineSpan_cell_eq_top i)]
      exact le_antisymm (hle _ ((M.cell i').point_mem_closedInterior m)) (h m)
    have htop := affineSpan_le.mpr hspan
    rw [M.affineSpan_cell_eq_top i', top_le_iff] at htop
    exact (M.cell i).points_notMem_affineSpan_faceOpposite j (htop ▸ AffineSubspace.mem_top _ _ _)
  set v := (M.cell i').points m
  -- Near `w`, a point with `f ≥ 0` is in the cell `i` and one with `f < 0` in the cell `i'`.
  set O := {y | ∀ l, l ≠ j →
    0 < (M.bc i).coord l y ∧ 0 < (M.bc i).coord l y - f y / f v * (M.bc i).coord l v}
  have hO : IsOpen O := by
    simp only [O, ofPred_forall]
    have hc (l : Fin (d + 1)) : Continuous ((M.bc i).coord l) :=
      ((M.bc i).coord l).continuous_of_finiteDimensional
    exact isOpen_iInter_of_finite fun l => isOpen_iInter_of_finite fun _ =>
      (isOpen_lt continuous_const (hc l)).inter (isOpen_lt continuous_const
        ((hc l).sub (((hc j).div_const _).mul continuous_const)))
  have hwO : w ∈ O := fun l hl => ⟨hw l hl, by simpa [f, hwj] using hw l hl⟩
  have hOsub : O ⊆ (M.cell i).closedInterior ∪ (M.cell i').closedInterior := by
    intro y hy
    by_cases hfy : 0 ≤ f y
    · refine Or.inl (M.mem_cell_iff.mpr fun l => ?_)
      by_cases hl : l = j
      · rwa [hl]
      · exact (hy l hl).1.le
    · refine Or.inr ?_
      exact (M.bc i).mem_of_coord_nonpos (M.cell i').convex_closedInterior
        ((M.cell i').point_mem_closedInterior m) (fun l hl => M.bc_apply i l ▸ hFi' l hl) hfv
        (not_le.mp hfy).le fun l hl => (hy l hl).2.le
  exact mem_interior.mpr ⟨O, hOsub, hO, hwO⟩

/-- A point of the relative interior of a facet that the cell `i` shares with another cell is an
interior point of the mesh region. -/
private theorem mem_interior_domain_of_shared {i i' : Fin M.numCells} {j : Fin (d + 1)}
    (hi : i' ≠ i) (hF : range ((M.cell i).faceOpposite j).points ⊆ range (M.cell i').points)
    {w : EuclideanSpace ℝ (Fin d)} (hwj : (M.bc i).coord j w = 0)
    (hw : ∀ l, l ≠ j → 0 < (M.bc i).coord l w) : w ∈ interior M.domain :=
  interior_mono (union_subset (M.closedInterior_subset_domain i)
    (M.closedInterior_subset_domain i')) (M.mem_interior_union_of_shared hi hF hwj hw)

/-- **Interior facets lie in the open mesh domain up to a null set.** If the facet of the cell `i`
opposite `j` is not a boundary facet, almost every point of it for the `(d - 1)`-dimensional
Hausdorff measure is an interior point of the mesh region: only points of faces of codimension two
can lie on the frontier. -/
theorem ae_mem_domainOpens_of_not_isBoundaryFacet {i : Fin M.numCells} {j : Fin (d + 1)}
    (h : ¬M.IsBoundaryFacet i j) :
    ∀ᵐ x ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict
      ((M.cell i).faceOpposite j).closedInterior, x ∈ M.domainOpens := by
  simp only [isBoundaryFacet_iff, not_forall, not_not] at h
  obtain ⟨i', hi', hF⟩ := h
  have hnull : ∀ᵐ x ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))),
      ∀ l, l ≠ j → ¬((M.bc i).coord j x = 0 ∧ (M.bc i).coord l x = 0) := by
    refine ae_all_iff.2 fun l ↦ ?_
    by_cases hl : l = j
    · simp [hl]
    · refine (measure_eq_zero_iff_ae_notMem.1
        ((M.cell i).euclideanHausdorffMeasure_setOf_coord_eq_zero_and_coord_eq_zero
          (M.affineSpan_cell_eq_top i) (Ne.symm hl))).mono fun x hx _ ↦ hx
  filter_upwards [ae_restrict_of_ae hnull, ae_restrict_mem
    ((M.cell i).faceOpposite j).isClosed_closedInterior.measurableSet] with x hx hxF
  obtain ⟨hx0, hxj⟩ := M.mem_facet_iff.mp hxF
  rw [← SetLike.mem_coe, coe_domainOpens]
  exact M.mem_interior_domain_of_shared hi' hF hxj fun l hl ↦
    (hx0 l).lt_of_ne fun h ↦ hx l hl ⟨hxj, h.symm⟩

/-- Two cells sharing a facet meet exactly in a closed facet of the first one, whose vertices are
vertices of the second one. -/
private theorem SharesFacet.exists_faceOpposite_subset_and_closedInterior_eq {M : SimplicialMesh d}
    {i i' : Fin M.numCells} (h : M.SharesFacet i i') :
    ∃ j, range ((M.cell i).faceOpposite j).points ⊆ range (M.cell i').points ∧
      ((M.cell i).faceOpposite j).closedInterior =
        (M.cell i).closedInterior ∩ (M.cell i').closedInterior := by
  obtain ⟨j, hj⟩ := h.exists_range_faceOpposite_points_eq
  exact ⟨j, hj ▸ inter_subset_right,
    by rw [← Affine.Simplex.convexHull_eq_closedInterior, hj, M.conforming]⟩

omit [NeZero d] in
/-- Two cells sharing a facet meet in the closure of the points of their intersection that are
interior to the mesh region. Hence an identity between functions into a Hausdorff space, continuous
on the two closed cells, holds on the whole intersection once it holds at the interior points of the
region. -/
theorem SharesFacet.closedInterior_inter_subset_closure {M : SimplicialMesh d}
    {i i' : Fin M.numCells} (h : M.SharesFacet i i') :
    (M.cell i).closedInterior ∩ (M.cell i').closedInterior ⊆
      closure ((M.cell i).closedInterior ∩ (M.cell i').closedInterior ∩ M.domainOpens) := by
  rintro x ⟨hx, hx'⟩
  rcases eq_or_ne d 0 with rfl | hd₀
  · -- In dimension zero the space is discrete, so the closed cells lie in the open region.
    exact subset_closure ⟨⟨hx, hx'⟩,
      M.interior_closedInterior_subset_domainOpens i (by
        rwa [(isOpen_discrete (M.cell i).closedInterior).interior_eq])⟩
  have : NeZero d := ⟨hd₀⟩
  -- The intersection is the facet of the cell `i` opposite some vertex `j`.
  obtain ⟨j, hF, hj⟩ := h.exists_faceOpposite_subset_and_closedInterior_eq
  have hxF : x ∈ ((M.cell i).faceOpposite j).closedInterior := hj ▸ ⟨hx, hx'⟩
  refine closure_mono ?_ ((M.cell i).closedInterior_faceOpposite_subset_closure_setOf_coord_pos
    (M.affineSpan_cell_eq_top i) j hxF)
  rintro w ⟨hwj, hw⟩
  have hwi := M.mem_cell_of_coord hwj hw
  exact ⟨⟨hwi, M.closedInterior_faceOpposite_subset_iff.2 hF
    (M.mem_facet_iff.mpr ⟨M.mem_cell_iff.mp hwi, hwj⟩)⟩,
    M.coe_domainOpens ▸ M.mem_interior_domain_of_shared h.ne.symm hF hwj hw⟩

/-- Two cells sharing a facet meet exactly in a closed facet of the first one. -/
theorem SharesFacet.exists_closedInterior_faceOpposite_eq {M : SimplicialMesh d}
    {i i' : Fin M.numCells} (h : M.SharesFacet i i') :
    ∃ j, ((M.cell i).faceOpposite j).closedInterior =
      (M.cell i).closedInterior ∩ (M.cell i').closedInterior :=
  let ⟨j, _, hj⟩ := h.exists_faceOpposite_subset_and_closedInterior_eq
  ⟨j, hj⟩

/-- Conversely, two cells meeting exactly in a closed facet of the first one share a facet. -/
theorem sharesFacet_of_closedInterior_faceOpposite_eq {i i' : Fin M.numCells} {j : Fin (d + 1)}
    (h : ((M.cell i).faceOpposite j).closedInterior =
      (M.cell i).closedInterior ∩ (M.cell i').closedInterior) : M.SharesFacet i i' := by
  have heq : range (M.cell i).points ∩ range (M.cell i').points =
      range ((M.cell i).faceOpposite j).points := by
    refine Subset.antisymm ?_ (subset_inter ?_
      (M.closedInterior_faceOpposite_subset_iff.1 (h ▸ inter_subset_right)))
    · rintro _ ⟨⟨m, rfl⟩, m', hm'⟩
      rw [Affine.Simplex.range_faceOpposite_points]
      -- A vertex of both cells lies in the common facet, so it is not the opposite vertex.
      exact ⟨m, (M.cell i).point_mem_closedInterior_faceOpposite_iff.1
        (h ▸ ⟨(M.cell i).point_mem_closedInterior m,
          hm' ▸ (M.cell i').point_mem_closedInterior m'⟩), rfl⟩
    · rw [Affine.Simplex.range_faceOpposite_points]
      exact image_subset_range _ _
  rw [sharesFacet_iff_ncard_inter, heq,
    ncard_range_of_injective ((M.cell i).faceOpposite j).independent.injective, Nat.card_fin,
    Nat.sub_add_cancel NeZero.one_le]

/-- Another cell with all vertices of a facet of the cell `i` shares a facet with `i`: it does not
have the remaining vertex, since the open cells are disjoint. -/
theorem sharesFacet_of_range_faceOpposite_subset {i i' : Fin M.numCells} {j : Fin (d + 1)}
    (hi : i' ≠ i) (hF : range ((M.cell i).faceOpposite j).points ⊆ range (M.cell i').points) :
    M.SharesFacet i i' := by
  have hj : (M.cell i).points j ∉ range (M.cell i').points := fun hj => by
    have hsub : (M.cell i).closedInterior ⊆ (M.cell i').closedInterior := by
      rw [← Affine.Simplex.convexHull_eq_closedInterior,
        ← Affine.Simplex.convexHull_eq_closedInterior]
      refine convexHull_mono (range_subset_iff.2 fun l => ?_)
      by_cases hl : l = j
      · rwa [hl]
      · exact hF (by rw [Affine.Simplex.range_faceOpposite_points]; exact ⟨l, hl, rfl⟩)
    obtain ⟨x, hx⟩ := (M.cell i).interior_closedInterior_nonempty finrank_euclideanSpace_fin
    exact disjoint_left.mp (M.disjoint_interior_closedInterior hi) (interior_mono hsub hx) hx
  refine M.sharesFacet_of_closedInterior_faceOpposite_eq (j := j) ?_
  rw [← Affine.Simplex.convexHull_eq_closedInterior, M.conforming]
  congr 1
  refine Subset.antisymm (subset_inter ?_ hF) ?_
  · rw [Affine.Simplex.range_faceOpposite_points]
    exact image_subset_range _ _
  · rintro _ ⟨⟨l, rfl⟩, hl⟩
    rw [Affine.Simplex.range_faceOpposite_points]
    exact ⟨l, fun hlj => hj (hlj ▸ hl), rfl⟩

omit [NeZero d] in
open MeasureTheory in
/-- **A shared facet lies in the open mesh region up to a surface-null set.** The points of the
intersection of two cells sharing a facet that are not interior points of the mesh region lie on
faces of codimension two of the first cell, so they form a null set for the `(d - 1)`-dimensional
Hausdorff measure. -/
theorem SharesFacet.euclideanHausdorffMeasure_inter_sdiff_eq_zero {M : SimplicialMesh d}
    {i i' : Fin M.numCells} (h : M.SharesFacet i i') :
    μHE[d - 1] (((M.cell i).closedInterior ∩ (M.cell i').closedInterior) \ M.domainOpens) = 0 := by
  rcases eq_or_ne d 0 with rfl | hd₀
  · -- In dimension zero the space is discrete, so the closed cells lie in the open region.
    refine measure_mono_null (t := ∅) (fun x ⟨⟨hx, _⟩, hxΩ⟩ => hxΩ ?_) measure_empty
    exact M.interior_closedInterior_subset_domainOpens i (by
      rwa [(isOpen_discrete (M.cell i).closedInterior).interior_eq])
  have : NeZero d := ⟨hd₀⟩
  obtain ⟨j, hF, hj⟩ := h.exists_faceOpposite_subset_and_closedInterior_eq
  refine measure_mono_null (t := ⋃ l : {l // l ≠ j},
      {x | (M.bc i).coord l x = 0 ∧ (M.bc i).coord j x = 0}) ?_ (measure_iUnion_null fun l =>
    (M.cell i).euclideanHausdorffMeasure_setOf_coord_eq_zero_and_coord_eq_zero
      (M.affineSpan_cell_eq_top i) l.property)
  rintro x ⟨hx, hxΩ⟩
  have hxF : x ∈ ((M.cell i).faceOpposite j).closedInterior := hj ▸ hx
  obtain ⟨hpos, hxj⟩ := M.mem_facet_iff.mp hxF
  -- If no other coordinate vanished, `x` would lie in the relative interior of the facet.
  by_contra hno
  simp only [mem_iUnion, mem_ofPred_eq, hxj, and_true, Subtype.exists, not_exists] at hno
  refine hxΩ ?_
  rw [M.coe_domainOpens]
  exact M.mem_interior_domain_of_shared h.ne.symm hF hxj fun l hl =>
    (hpos l).lt_of_ne fun h0 => hno l hl h0.symm

/-! ### The frontier of the mesh region -/

/-- Every closed boundary facet lies in the frontier of the mesh region. -/
theorem IsBoundaryFacet.closedInterior_subset_frontier {M : SimplicialMesh d}
    {i : Fin M.numCells} {j : Fin (d + 1)} (hb : M.IsBoundaryFacet i j) :
    ((M.cell i).faceOpposite j).closedInterior ⊆ frontier M.domain := by
  intro x hx
  refine closure_minimal ?_ isClosed_frontier
    ((M.cell i).closedInterior_faceOpposite_subset_closure_setOf_coord_pos
      (M.affineSpan_cell_eq_top i) j hx)
  rintro w ⟨hwj, hw⟩
  exact M.mem_frontier_of_isBoundaryFacet hb hwj hw

/-- The set of points of the mesh region lying on a face of codimension two of a cell, that is,
with two vanishing barycentric coordinates in some cell containing them. -/
private def ridgeSet : Set (EuclideanSpace ℝ (Fin d)) :=
  {y | ∃ i, y ∈ (M.cell i).closedInterior ∧
    ∃ l l', l ≠ l' ∧ (M.bc i).coord l y = 0 ∧ (M.bc i).coord l' y = 0}

/-- For any point `y` outside the mesh region and any nonempty open set `U`, some segment from `y`
to a point of `U` avoids the faces of codimension two of the cells. -/
private theorem exists_lineMap_notMem_ridgeSet {y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∉ M.domain) {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    (hne : U.Nonempty) :
    ∃ z ∈ U, ∀ t : ℝ, AffineMap.lineMap y z t ∉ M.ridgeSet := by
  classical
  -- The faces of codimension two span affine subspaces of codimension at least two.
  let κ := {k : Fin M.numCells × Fin (d + 1) × Fin (d + 1) // k.2.1 ≠ k.2.2 ∧ 2 ≤ d}
  let S : κ → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)) := fun k =>
    affineSpan ℝ ↑(((({k.val.2.1, k.val.2.2} : Finset (Fin (d + 1)))ᶜ).image
      (M.cell k.val.1).points))
  have hS : ∀ k, finrank ℝ (S k).direction + 1 < finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    rintro ⟨⟨i, l, l'⟩, hll', hd⟩
    have hcard : (({l, l'} : Finset (Fin (d + 1)))ᶜ).card = (d - 2) + 1 := by
      rw [Finset.card_compl, Finset.card_pair hll', Fintype.card_fin]
      omega
    have h := finrank_vectorSpan_image_finset_le ℝ (M.cell i).points _ hcard
    dsimp only [S]
    rw [direction_affineSpan, finrank_euclideanSpace_fin]
    omega
  have hE : M.ridgeSet ⊆ ⋃ k, (S k : Set (EuclideanSpace ℝ (Fin d))) := by
    rintro x ⟨i, -, l, l', hll', hl, hl'⟩
    -- A point of a `1`-simplex has only two coordinates, which cannot both vanish.
    have hd : 2 ≤ d := by
      by_contra hd
      have hsum := (M.bc i).sum_coord_apply_eq_one x
      have huniv : (Finset.univ : Finset (Fin (d + 1))) = {l, l'} := by
        refine (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_).symm
        rw [Finset.card_pair hll', Finset.card_univ, Fintype.card_fin]
        have := NeZero.ne d
        omega
      rw [huniv, Finset.sum_pair hll', hl, hl'] at hsum
      norm_num at hsum
    refine mem_iUnion.mpr ⟨⟨⟨i, l, l'⟩, hll', hd⟩, ?_⟩
    have hmem : x ∈ affineSpan ℝ (⇑(M.bc i) '' ↑(({l, l'} : Finset (Fin (d + 1)))ᶜ)) := by
      rw [AffineBasis.mem_affineSpan_image_iff]
      intro m hm
      simp only [Finset.coe_compl, Finset.coe_insert, Finset.coe_singleton, mem_compl_iff,
        not_not, mem_insert_iff, mem_singleton_iff] at hm
      rcases hm with rfl | rfl
      · exact hl
      · exact hl'
    rw [M.coe_bc, ← Finset.coe_image] at hmem
    exact hmem
  have hyE : y ∉ M.ridgeSet := fun ⟨i, hyi, _⟩ => hy (M.closedInterior_subset_domain i hyi)
  obtain ⟨z, hzU, -, hz⟩ := AffineSubspace.exists_mem_open_lineMaps_avoid_set S hS
    (fun e : Empty => e.elim) (fun e => e.elim) hE (fun _ : Unit => y) (fun _ => hyE) hU hne
  exact ⟨z, hzU, hz ()⟩

/-- Some ball about a point meets only those closed cells and closed facets that contain it. -/
private theorem exists_ball_forall_mem (x : EuclideanSpace ℝ (Fin d)) :
    ∃ r > 0, (∀ i, ∀ w ∈ Metric.ball x r, w ∈ (M.cell i).closedInterior →
        x ∈ (M.cell i).closedInterior) ∧
      ∀ i j, ∀ w ∈ Metric.ball x r, w ∈ ((M.cell i).faceOpposite j).closedInterior →
        x ∈ ((M.cell i).faceOpposite j).closedInterior := by
  have hcell := (locallyFinite_of_finite fun i => (M.cell i).closedInterior).eventually_subset
    (fun i => (M.cell i).isClosed_closedInterior) x
  have hfacet := (locallyFinite_of_finite fun q : Fin M.numCells × Fin (d + 1) =>
    ((M.cell q.1).faceOpposite q.2).closedInterior).eventually_subset
    (fun q => ((M.cell q.1).faceOpposite q.2).isClosed_closedInterior) x
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hcell.and hfacet)
  refine ⟨r, hr, fun i w hw hwi => (hball w hw).1 hwi, fun i j w hw hwj => ?_⟩
  have hsub := (hball w hw).2
  exact hsub (a := (i, j)) hwj

/-- A point of a closed cell that is neither interior to it nor on a face of codimension two lies
in the relative interior of one of its facets. -/
private theorem exists_coord_eq_zero_of_notMem_ridgeSet {i : Fin M.numCells}
    {w : EuclideanSpace ℝ (Fin d)} (hwi : w ∈ (M.cell i).closedInterior) (hwE : w ∉ M.ridgeSet)
    (hwint : w ∉ interior (M.cell i).closedInterior) :
    ∃ j, (M.bc i).coord j w = 0 ∧ ∀ l, l ≠ j → 0 < (M.bc i).coord l w := by
  obtain ⟨j, hj⟩ : ∃ j, (M.bc i).coord j w ≤ 0 := by
    by_contra! h
    exact hwint (M.mem_interior_cell_iff.mpr h)
  have hwj : (M.bc i).coord j w = 0 := le_antisymm hj (M.mem_cell_iff.mp hwi j)
  exact ⟨j, hwj, fun l hl => (M.mem_cell_iff.mp hwi l).lt_of_ne fun h =>
    hwE ⟨i, hwi, l, j, hl, h.symm, hwj⟩⟩

/-- **Boundary facets in the star of a frontier point.** Let `x` be a frontier point of the mesh
region and `i` a cell containing it. Then some boundary facet containing `x` belongs to a cell that
is joined to `i` by a chain of cells containing `x`, consecutive ones sharing a facet. The star of
`x` need not be connected in this way. -/
theorem exists_reflTransGen_isBoundaryFacet_of_mem_frontier {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ frontier M.domain) {i : Fin M.numCells} (hi : x ∈ (M.cell i).closedInterior) :
    ∃ a j, Relation.ReflTransGen (fun a b => M.SharesFacet a b ∧ x ∈ (M.cell a).closedInterior ∧
        x ∈ (M.cell b).closedInterior) i a ∧
      M.IsBoundaryFacet a j ∧ x ∈ ((M.cell a).faceOpposite j).closedInterior := by
  set R := Relation.ReflTransGen (fun a b => M.SharesFacet a b ∧ x ∈ (M.cell a).closedInterior ∧
    x ∈ (M.cell b).closedInterior)
  -- `S` is the union of the cells joined to `i`.
  set S := ⋃ a ∈ {a | R i a}, (M.cell a).closedInterior
  have hSmem {a} (ha : R i a) : (M.cell a).closedInterior ⊆ S :=
    subset_biUnion_of_mem (u := fun a => (M.cell a).closedInterior) ha
  have hS : IsClosed S :=
    (toFinite _).isClosed_biUnion fun a _ => (M.cell a).isClosed_closedInterior
  -- A ball about `x` meets only the cells and the closed facets that contain `x`.
  obtain ⟨r, hr, hrcell, hrfacet⟩ := M.exists_ball_forall_mem x
  -- It contains a point `y` outside the region and interior points of the cell `i`.
  rw [M.isClosed_domain.frontier_eq] at hx
  obtain ⟨y, hyB, hyD⟩ : ∃ y ∈ Metric.ball x r, y ∉ M.domain := by
    by_contra! h
    exact hx.2 (mem_interior.mpr ⟨_, h, Metric.isOpen_ball, Metric.mem_ball_self hr⟩)
  have hUne : (Metric.ball x r ∩ interior (M.cell i).closedInterior).Nonempty := by
    have hcl : x ∈ closure (interior (M.cell i).closedInterior) := by
      rw [(M.cell i).convex_closedInterior.closure_interior_eq_closure_of_nonempty_interior
        ((M.cell i).interior_closedInterior_nonempty finrank_euclideanSpace_fin)]
      exact subset_closure hi
    exact mem_closure_iff.mp hcl _ Metric.isOpen_ball (Metric.mem_ball_self hr)
  obtain ⟨z, ⟨hzB, hzi⟩, hzE⟩ := M.exists_lineMap_notMem_ridgeSet hyD
    (Metric.isOpen_ball.inter isOpen_interior) hUne
  -- The segment from `y` to `z` meets the frontier of `S` at a point `w` of the ball.
  have hyS : y ∉ S := fun hy => hyD <| by
    obtain ⟨a, -, ha⟩ := mem_iUnion₂.mp hy
    exact M.closedInterior_subset_domain a ha
  have hseg : IsPreconnected (AffineMap.lineMap y z '' Icc (0 : ℝ) 1) :=
    isPreconnected_Icc.image _ AffineMap.lineMap_continuous.continuousOn
  obtain ⟨_, ⟨t₀, ht₀, rfl⟩, hwF⟩ := hseg.inter_frontier_nonempty (V := S)
      ⟨z, ⟨1, right_mem_Icc.mpr zero_le_one, AffineMap.lineMap_apply_one y z⟩,
        hSmem .refl (interior_subset hzi)⟩
      ⟨y, ⟨0, left_mem_Icc.mpr zero_le_one, AffineMap.lineMap_apply_zero y z⟩, hyS⟩
  have hwB := (convex_ball x r).lineMap_mem hyB hzB ht₀
  rw [hS.frontier_eq] at hwF
  obtain ⟨a, ha, hwa⟩ := mem_iUnion₂.mp hwF.1
  obtain ⟨j, hwj, hw⟩ := M.exists_coord_eq_zero_of_notMem_ridgeSet hwa (hzE t₀)
    fun h => hwF.2 (interior_mono (hSmem ha) h)
  have hwf := M.mem_facet_iff.mpr ⟨M.mem_cell_iff.mp hwa, hwj⟩
  refine ⟨a, j, ha, ?_, hrfacet a j _ hwB hwf⟩
  -- A cell across the facet would contain `x`, so `w` would be an interior point of `S`.
  by_contra hb
  simp only [isBoundaryFacet_iff, not_forall, not_not] at hb
  obtain ⟨i', hi', hF⟩ := hb
  have hi'x := hrcell i' _ hwB (M.closedInterior_faceOpposite_subset_iff.2 hF hwf)
  exact hwF.2 (interior_mono (union_subset (hSmem ha) (hSmem (ha.tail
    ⟨M.sharesFacet_of_range_faceOpposite_subset hi' hF, hrcell a _ hwB hwa, hi'x⟩)))
    (M.mem_interior_union_of_shared hi' hF hwj hw))

/-- Every frontier point of the mesh region lies in a closed boundary facet. -/
theorem exists_isBoundaryFacet_of_mem_frontier {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ frontier M.domain) :
    ∃ i j, M.IsBoundaryFacet i j ∧ x ∈ ((M.cell i).faceOpposite j).closedInterior := by
  obtain ⟨i, hi⟩ := M.mem_domain.mp (M.isClosed_domain.frontier_subset hx)
  obtain ⟨a, j, -, hb, hxa⟩ := M.exists_reflTransGen_isBoundaryFacet_of_mem_frontier hx hi
  exact ⟨a, j, hb, hxa⟩

/-- **The frontier of a mesh.** The frontier of the mesh region is the union of the closed
boundary facets. -/
theorem frontier_domain_eq_iUnion :
    frontier M.domain =
      ⋃ (i) (j) (_ : M.IsBoundaryFacet i j), ((M.cell i).faceOpposite j).closedInterior := by
  ext x
  simp only [mem_iUnion, exists_prop]
  refine ⟨M.exists_isBoundaryFacet_of_mem_frontier, ?_⟩
  rintro ⟨i, j, hb, hx⟩
  exact hb.closedInterior_subset_frontier hx

end SimplicialMesh

end TauCeti
