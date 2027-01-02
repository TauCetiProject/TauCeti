/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.SimplicialComplex.Subdivision
public import TauCeti.NumericalAnalysis.FiniteElement.Neighbor
import TauCeti.Analysis.Convex.Topology
import TauCeti.Geometry.Euclidean.Volume.Simplex
import TauCeti.LinearAlgebra.AffineSpace.Simplex.Basic
import TauCeti.MeasureTheory.Integral.Bochner.Basic

/-!
# Refinements of simplicial meshes

A mesh `M'` is a refinement of a mesh `M` if both cover the same region and every cell of `M'` lies
in a cell of `M` (`TauCeti.SimplicialMesh.IsRefinement`). Equivalently, the simplicial complex of
`M'` is a subdivision of that of `M` (`TauCeti.SimplicialMesh.isRefinement_iff_isSubdivision`).
Meshes produced by bisection or by uniform subdivision of cells are of this kind, and piecewise
polynomials on `M` are then piecewise polynomials on `M'`. In positive dimension the cell of `M`
containing a given cell `K'` of `M'` is unique; it is the parent of `K'`
(`TauCeti.SimplicialMesh.IsRefinement.parent`).

To compare quantities on the two meshes, such as the residual indicators of adaptive finite element
methods, one splits integrals over the cells and the facets of `M` into integrals over those of
`M'`:

* `TauCeti.SimplicialMesh.IsRefinement.sum_setIntegral_closedInterior`: the integral over a cell of
  `M` of a function integrable on it is the sum of the integrals over its subcells;
* `TauCeti.SimplicialMesh.IsRefinement.neighbor_eq_some_or_exists_subset_faceOpposite`: a facet of
  a cell `K'` of `M'` either separates `K'` from a cell with the same parent, or it lies in a facet
  of the parent, with the same outward unit normal and with matching neighbours;
* `TauCeti.SimplicialMesh.IsRefinement.map_parent_neighbor_eq`: the neighbours match across any
  facet of a cell of `M'` contained in a facet of its parent;
* `TauCeti.SimplicialMesh.IsRefinement.sum_setIntegral_faceOpposite`: the integral over a facet of
  a cell of `M` of a function integrable on it is the sum of the integrals over the facets of the
  subcells that lie in it.

The second statement needs no combinatorial description of the refinement. The centroid of a facet
of `K'` lies in the open parent or on its boundary. In the first case the cell across the facet has
the same parent. In the second case the whole facet lies in the facet of the parent containing the
centroid.

## References

* The definitions and proofs are adapted from the unmerged Tau Ceti pull request #72467 by JeWe37.
-/

public section

open MeasureTheory Set Affine.Simplex

namespace TauCeti.SimplicialMesh

variable {d : ℕ}

/-- The mesh `M'` is a **refinement** of the mesh `M`: both cover the same region, and every cell
of `M'` lies in a cell of `M`. -/
structure IsRefinement (M M' : SimplicialMesh d) : Prop where
  /-- The two meshes cover the same region. -/
  domain_eq : M'.domain = M.domain
  /-- Every cell of the refinement lies in a cell of the original mesh. -/
  exists_closedInterior_subset : ∀ j, ∃ i, (M'.cell j).closedInterior ⊆ (M.cell i).closedInterior

variable {M M' M'' : SimplicialMesh d}

/-- A mesh refines another one iff its simplicial complex is a subdivision of the other complex. It
suffices to compare cells, since every simplex of the complexes is a face of a cell. -/
theorem isRefinement_iff_isSubdivision :
    M.IsRefinement M' ↔ M'.toSimplicialComplex.IsSubdivision M.toSimplicialComplex := by
  have hull (N : SimplicialMesh d) (i : Fin N.numCells) :
      convexHull ℝ (N.cellVertices i : Set (EuclideanSpace ℝ (Fin d))) =
        (N.cell i).closedInterior := by
    rw [coe_cellVertices, convexHull_eq_closedInterior]
  have hface (N : SimplicialMesh d) (i : Fin N.numCells) :
      N.cellVertices i ∈ N.toSimplicialComplex.faces :=
    (N.mem_toSimplicialComplex_faces _).2
      ⟨Finset.card_pos.1 (by rw [card_cellVertices]; exact d.succ_pos), i, subset_rfl⟩
  refine ⟨fun h ↦ ⟨by simpa using h.domain_eq, fun s hs ↦ ?_⟩,
    fun h ↦ ⟨by simpa using h.space_eq, fun j ↦ ?_⟩⟩
  · obtain ⟨-, j, hj⟩ := (M'.mem_toSimplicialComplex_faces s).1 hs
    obtain ⟨i, hi⟩ := h.exists_closedInterior_subset j
    refine ⟨M.cellVertices i, hface M i, (convexHull_mono (Finset.coe_subset.2 hj)).trans ?_⟩
    rwa [hull, hull]
  · obtain ⟨t, ht, hjt⟩ := h.exists_convexHull_subset (hface M' j)
    obtain ⟨-, i, hi⟩ := (M.mem_toSimplicialComplex_faces t).1 ht
    refine ⟨i, ?_⟩
    rw [← hull, ← hull]
    exact hjt.trans (convexHull_mono (Finset.coe_subset.2 hi))

namespace IsRefinement

/-- A mesh refines itself. -/
@[refl]
theorem refl (M : SimplicialMesh d) : M.IsRefinement M :=
  isRefinement_iff_isSubdivision.2 (.refl _)

/-- A refinement of a refinement is a refinement. -/
@[trans]
theorem trans (h : M.IsRefinement M') (h' : M'.IsRefinement M'') : M.IsRefinement M'' :=
  isRefinement_iff_isSubdivision.2
    ((isRefinement_iff_isSubdivision.1 h').trans (isRefinement_iff_isSubdivision.1 h))

/-- A refinement has the same open mesh domain. -/
theorem domainOpens_eq (h : M.IsRefinement M') : M'.domainOpens = M.domainOpens := by
  ext1
  rw [coe_domainOpens, coe_domainOpens, h.domain_eq]

/-- The **parent** of a cell of a refinement: the cell of the original mesh containing it. -/
noncomputable def parent (h : M.IsRefinement M') (j : Fin M'.numCells) : Fin M.numCells :=
  (h.exists_closedInterior_subset j).choose

/-- A cell of a refinement lies in its parent. -/
theorem closedInterior_subset_parent (h : M.IsRefinement M') (j : Fin M'.numCells) :
    (M'.cell j).closedInterior ⊆ (M.cell (h.parent j)).closedInterior :=
  (h.exists_closedInterior_subset j).choose_spec

variable [NeZero d]

/-- A cell of a refinement that meets the open cell `i` of the original mesh has the parent `i`. -/
theorem parent_eq_of_mem_interior (h : M.IsRefinement M') {i : Fin M.numCells}
    {j : Fin M'.numCells} {x : EuclideanSpace ℝ (Fin d)}
    (hi : x ∈ interior (M.cell i).closedInterior) (hj : x ∈ (M'.cell j).closedInterior) :
    h.parent j = i := by
  rw [(M.cell i).interior_closedInterior (M.affineSpan_cell_eq_top i)] at hi
  exact (eq_of_mem_interior_of_mem_closedInterior hi (h.closedInterior_subset_parent j hj)).symm

/-- The parent of a cell of a refinement is the only cell of the original mesh containing it. -/
theorem parent_eq_iff (h : M.IsRefinement M') {i : Fin M.numCells} {j : Fin M'.numCells} :
    h.parent j = i ↔ (M'.cell j).closedInterior ⊆ (M.cell i).closedInterior := by
  refine ⟨fun hj ↦ hj ▸ h.closedInterior_subset_parent j, fun hj ↦ ?_⟩
  obtain ⟨x, hx⟩ := (M'.cell j).interior_closedInterior_nonempty finrank_euclideanSpace_fin
  exact h.parent_eq_of_mem_interior (interior_mono hj hx) (interior_subset hx)

/-- Every cell of the original mesh has a subcell: the parent map is surjective. -/
theorem parent_surjective (h : M.IsRefinement M') : Function.Surjective h.parent := by
  intro i
  obtain ⟨x, hx⟩ := (M.cell i).interior_closedInterior_nonempty finrank_euclideanSpace_fin
  obtain ⟨j, hj⟩ := M'.mem_domain.1
    (h.domain_eq ▸ M.closedInterior_subset_domain i (interior_subset hx))
  exact ⟨j, h.parent_eq_of_mem_interior hx hj⟩

/-- The parent map of the trivial refinement is the identity. -/
@[simp]
theorem parent_refl (M : SimplicialMesh d) : (IsRefinement.refl M).parent = id :=
  funext fun _ ↦ (parent_eq_iff _).2 subset_rfl

omit [NeZero d] in
/-- The parent map of a composite refinement is the composition of the parent maps. This is not a
`simp` lemma: by proof irrelevance the left-hand side matches every refinement of `M` by `M''`. -/
theorem parent_trans (h : M.IsRefinement M') (h' : M'.IsRefinement M'') :
    (h.trans h').parent = h.parent ∘ h'.parent := by
  funext l
  rcases eq_zero_or_neZero d with rfl | _
  · -- In dimension zero all cells are equal, so the same parent is chosen for all of them.
    have hl : M''.cell l = M'.cell (h'.parent l) :=
      Affine.Simplex.ext fun _ ↦ Subsingleton.elim _ _
    rw [Function.comp_apply, parent, parent]
    congr 1
    rw [hl]
  · exact (parent_eq_iff _).2
      ((h'.closedInterior_subset_parent l).trans (h.closedInterior_subset_parent _))

/-- Every point of a cell of the original mesh lies in one of its subcells. -/
theorem exists_parent_eq_and_mem_closedInterior (h : M.IsRefinement M') {i : Fin M.numCells}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ (M.cell i).closedInterior) :
    ∃ j, h.parent j = i ∧ x ∈ (M'.cell j).closedInterior := by
  -- The subcells cover the open cell, since every other cell of the refinement misses it.
  have hcov : interior (M.cell i).closedInterior ⊆
      ⋃ j : {j // h.parent j = i}, (M'.cell j).closedInterior := by
    intro y hy
    obtain ⟨j, hj⟩ := M'.mem_domain.1
      (h.domain_eq ▸ M.closedInterior_subset_domain i (interior_subset hy))
    exact mem_iUnion.2 ⟨⟨j, h.parent_eq_of_mem_interior hy hj⟩, hj⟩
  have hx' : x ∈ closure (interior (M.cell i).closedInterior) := by
    rwa [← (M.cell i).coe_cellOpen, (M.cell i).closure_cellOpen
      ((M.cell i).cellOpen_nonempty (M.affineSpan_cell_eq_top i))]
  obtain ⟨j, hj⟩ := mem_iUnion.1 (closure_minimal hcov
    (isClosed_iUnion_of_finite fun j ↦ (M'.cell j).isClosed_closedInterior) hx')
  exact ⟨j, j.property, hj⟩

/-- **Integration over a refined cell.** The integral over a cell of the original mesh is the sum of
the integrals over the cells of the refinement that it contains, for a function integrable on the
cell of the original mesh. -/
theorem sum_setIntegral_closedInterior (h : M.IsRefinement M') {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {i : Fin M.numCells} {f : EuclideanSpace ℝ (Fin d) → F}
    (hf : IntegrableOn f (M.cell i).closedInterior) :
    ∑ j with h.parent j = i, ∫ x in (M'.cell j).closedInterior, f x =
      ∫ x in (M.cell i).closedInterior, f x := by
  -- The subcells cover the cell and overlap only in null sets.
  have hcov : ⋃ j ∈ ({j | h.parent j = i} : Finset _), (M'.cell j).closedInterior =
      (M.cell i).closedInterior := by
    refine subset_antisymm (iUnion₂_subset fun j hj ↦ h.parent_eq_iff.1 (by simpa using hj)) ?_
    intro x hx
    obtain ⟨j, hj, hxj⟩ := h.exists_parent_eq_and_mem_closedInterior hx
    exact mem_iUnion₂.2 ⟨j, by simpa using hj, hxj⟩
  rw [← hcov] at hf ⊢
  exact (TauCeti.MeasureTheory.integral_biUnion_finset₀ _
    (fun j _ j' _ hjj' ↦ M'.pairwise_aedisjoint_closedInterior hjj')
    (fun j _ ↦ (M'.cell j).isClosed_closedInterior.measurableSet.nullMeasurableSet) hf).symm

/-- If a cell `j'` lies across a facet of the cell `j` of a refinement and this facet lies in a
facet of the parent of `j`, then `j'` has another parent. -/
private theorem parent_ne_of_neighbor_eq_some (h : M.IsRefinement M') {j j' : Fin M'.numCells}
    {b a : Fin (d + 1)} (hn : M'.neighbor j b = some j')
    (hF : ((M'.cell j).faceOpposite b).closedInterior ⊆
      ((M.cell (h.parent j)).faceOpposite a).closedInterior) : h.parent j' ≠ h.parent j := by
  intro hj'
  obtain ⟨⟨j'', b'⟩, hp, rfl⟩ := Option.map_eq_some_iff.1 (M'.neighbor_def j b ▸ hn)
  -- Both cells would have the outward normal of the large facet, but their normals are opposite.
  have h₁ := facetNormal_eq_of_faceOppositeCentroid_mem (h.closedInterior_subset_parent j)
    (hF ((M'.cell j).faceOppositeCentroid_mem_closedInterior_faceOpposite b))
  have h₂ := facetNormal_eq_of_faceOppositeCentroid_mem (h.parent_eq_iff.1 hj')
    (hF (M'.closedInterior_faceOpposite_eq_of_neighborFacet_eq_some hp ▸
      (M'.cell j'').faceOppositeCentroid_mem_closedInterior_faceOpposite b'))
  rw [M'.facetNormal_eq_neg_of_neighborFacet_eq_some hp, h₁] at h₂
  have hν := (M.cell (h.parent j)).norm_facetNormal a
  have h₃ := congrArg (inner ℝ ((M.cell (h.parent j)).facetNormal a)) h₂
  rw [inner_neg_right, real_inner_self_eq_norm_sq, hν] at h₃
  norm_num at h₃

/-- If the facet of the cell `j` of a refinement opposite `b` lies in the facet of its parent
opposite `a`, then the parent of the cell across the first facet is the cell across the second one,
if there is any, and otherwise both are boundary facets. -/
theorem map_parent_neighbor_eq (h : M.IsRefinement M') {j : Fin M'.numCells}
    {b a : Fin (d + 1)} (hF : ((M'.cell j).faceOpposite b).closedInterior ⊆
      ((M.cell (h.parent j)).faceOpposite a).closedInterior) :
    (M'.neighbor j b).map h.parent = M.neighbor (h.parent j) a := by
  have hpos := ((M'.cell j).faceOpposite b).euclideanHausdorffMeasure_closedInterior_pos.ne'
  cases hn : M'.neighbor j b with
  | none =>
    refine ((M.neighbor_eq_none_iff).2 (by_contra fun hb ↦ hpos ?_)).symm
    -- The facet lies in the frontier, and almost no point of an interior facet does.
    have hae := (ae_restrict_iff' (isClosed_closedInterior _).measurableSet).1
      (M.ae_mem_domainOpens_of_not_isBoundaryFacet hb)
    refine measure_mono_null (t := {x | ¬_}) ?_ (ae_iff.1 hae)
    intro x hx hx'
    have hfr := (M'.neighbor_eq_none_iff.1 hn).closedInterior_subset_frontier hx
    rw [h.domain_eq] at hfr
    exact hfr.2 (M.coe_domainOpens ▸ hx' (hF hx))
  | some j' =>
    refine ((M.neighbor_eq_some_or_euclideanHausdorffMeasure_inter_eq_zero
      (h.parent_ne_of_neighbor_eq_some hn hF) a).resolve_right fun h0 ↦ hpos ?_).symm
    exact measure_mono_null (subset_inter hF
      (((M'.neighbor_eq_some_iff_closedInterior_subset).1 hn).2.trans
        (h.closedInterior_subset_parent j'))) h0

/-- **Facets of a refinement.** Let `j` be a cell of a refinement with the parent `i`. The facet of
`j` opposite `b` either separates `j` from another cell with the parent `i`, or it lies in a facet
of `i`. In the second case both facets have the same outward unit normal, and the parent of the
cell across the smaller facet is the cell across the larger one, if there is any. -/
theorem neighbor_eq_some_or_exists_subset_faceOpposite (h : M.IsRefinement M')
    (j : Fin M'.numCells) (b : Fin (d + 1)) :
    (∃ j', M'.neighbor j b = some j' ∧ h.parent j' = h.parent j) ∨
      ∃ a, ((M'.cell j).faceOpposite b).closedInterior ⊆
          ((M.cell (h.parent j)).faceOpposite a).closedInterior ∧
        (M'.cell j).facetNormal b = (M.cell (h.parent j)).facetNormal a ∧
        (M'.neighbor j b).map h.parent = M.neighbor (h.parent j) a := by
  set i := h.parent j
  have hw := (M'.cell j).faceOppositeCentroid_mem_closedInterior_faceOpposite b
  set w := (M'.cell j).faceOppositeCentroid b
  have hwi := h.closedInterior_subset_parent j
    ((M'.cell j).closedInterior_faceOpposite_subset_closedInterior b hw)
  by_cases hint : w ∈ interior (M.cell i).closedInterior
  · -- The facet meets the open parent, so it is interior and the cell across it has this parent.
    left
    cases hn : M'.neighbor j b with
    | none =>
      have hfr := (M'.neighbor_eq_none_iff.1 hn).closedInterior_subset_frontier hw
      rw [h.domain_eq] at hfr
      exact (hfr.2 (interior_mono (M.closedInterior_subset_domain i) hint)).elim
    | some j' =>
      exact ⟨j', rfl, h.parent_eq_of_mem_interior hint
        (((M'.neighbor_eq_some_iff_closedInterior_subset).1 hn).2 hw)⟩
  · right
    rw [(M.cell i).interior_closedInterior (M.affineSpan_cell_eq_top i)] at hint
    obtain ⟨a, hwa⟩ := mem_iUnion.1 ((M.cell i).closedInterior_sdiff_interior.subset ⟨hwi, hint⟩)
    have hF := closedInterior_subset_faceOpposite_of_centroid_mem
      (((M'.cell j).closedInterior_faceOpposite_subset_closedInterior b).trans
        (h.closedInterior_subset_parent j)) hwa
    exact ⟨a, hF, facetNormal_eq_of_faceOppositeCentroid_mem
      (h.closedInterior_subset_parent j) hwa, h.map_parent_neighbor_eq hF⟩

/-- Two different facets of cells of a refinement with the same parent meet in a null set if they
lie in the same facet of the parent. -/
private theorem euclideanHausdorffMeasure_inter_faceOpposite_eq_zero (h : M.IsRefinement M')
    {j j' : Fin M'.numCells} {b b' a : Fin (d + 1)} (hp : (j, b) ≠ (j', b'))
    (hj : h.parent j' = h.parent j)
    (hF : ((M'.cell j).faceOpposite b).closedInterior ⊆
      ((M.cell (h.parent j)).faceOpposite a).closedInterior) :
    (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))
      (((M'.cell j).faceOpposite b).closedInterior ∩
        ((M'.cell j').faceOpposite b').closedInterior) = 0 := by
  rcases eq_or_ne j' j with rfl | hne
  · exact (M'.cell j').aedisjoint_closedInterior_faceOpposite fun hb ↦ hp (by rw [hb])
  · refine measure_mono_null (inter_subset_inter_right _
      ((M'.cell j').closedInterior_faceOpposite_subset_closedInterior b')) ?_
    exact (M'.neighbor_eq_some_or_euclideanHausdorffMeasure_inter_eq_zero hne b).resolve_left
      fun hn ↦ h.parent_ne_of_neighbor_eq_some hn hF hj

open Classical in
/-- **Integration over a refined facet.** The integral over the facet of the cell `i` opposite `a`
is the sum of the integrals over the facets of the subcells of `i` that lie in it, for a function
integrable on the facet of `i`. -/
theorem sum_setIntegral_faceOpposite (h : M.IsRefinement M') {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {i : Fin M.numCells} {a : Fin (d + 1)} {g : EuclideanSpace ℝ (Fin d) → F}
    (hg : IntegrableOn g ((M.cell i).faceOpposite a).closedInterior μHE[d - 1]) :
    ∑ p : Fin M'.numCells × Fin (d + 1) with h.parent p.1 = i ∧
        ((M'.cell p.1).faceOpposite p.2).closedInterior ⊆
          ((M.cell i).faceOpposite a).closedInterior,
      ∫ x in ((M'.cell p.1).faceOpposite p.2).closedInterior, g x ∂μHE[d - 1] =
        ∫ x in ((M.cell i).faceOpposite a).closedInterior, g x ∂μHE[d - 1] := by
  set S : Finset (Fin M'.numCells × Fin (d + 1)) := {p | h.parent p.1 = i ∧
    ((M'.cell p.1).faceOpposite p.2).closedInterior ⊆ ((M.cell i).faceOpposite a).closedInterior}
  have hS (p : Fin M'.numCells × Fin (d + 1)) : p ∈ S ↔ h.parent p.1 = i ∧
      ((M'.cell p.1).faceOpposite p.2).closedInterior ⊆
        ((M.cell i).faceOpposite a).closedInterior := by simp [S]
  have hsub : ⋃ p ∈ S, ((M'.cell p.1).faceOpposite p.2).closedInterior ⊆
      ((M.cell i).faceOpposite a).closedInterior := iUnion₂_subset fun p hp ↦ ((hS p).1 hp).2
  -- Almost no point of the facet lies in two different facets of a subcell.
  have hnull : ∀ᵐ x ∂μHE[d - 1], ∀ (j : Fin M'.numCells) (b c : Fin (d + 1)), b ≠ c →
      x ∉ ((M'.cell j).faceOpposite b).closedInterior ∩
        ((M'.cell j).faceOpposite c).closedInterior := by
    simp only [ae_all_iff]
    exact fun j b c hbc ↦ measure_eq_zero_iff_ae_notMem.1
      ((M'.cell j).aedisjoint_closedInterior_faceOpposite hbc)
  -- A subcell spans the space, so it does not lie in the facet.
  have hnot (j : Fin M'.numCells) :
      ¬ (M'.cell j).closedInterior ⊆ ((M.cell i).faceOpposite a).closedInterior := fun hj ↦ by
    have hle := affineSpan_le.2 (range_subset_iff.2 fun l ↦
      closedInterior_subset_affineSpan (hj ((M'.cell j).point_mem_closedInterior l)))
    rw [M'.affineSpan_cell_eq_top j] at hle
    exact (M.cell i).points_notMem_affineSpan_faceOpposite a (hle (AffineSubspace.mem_top ℝ _ _))
  have hae : (⋃ p ∈ S, ((M'.cell p.1).faceOpposite p.2).closedInterior) =ᵐ[μHE[d - 1]]
      ((M.cell i).faceOpposite a).closedInterior := by
    refine hsub.eventuallySubset.antisymm ?_
    filter_upwards [hnull] with x hx hxa
    obtain ⟨j, rfl, hxj⟩ := h.exists_parent_eq_and_mem_closedInterior
      ((M.cell i).closedInterior_faceOpposite_subset_closedInterior a hxa)
    rcases exists_mem_closedInterior_faceOpposite_of_subset (h.closedInterior_subset_parent j)
      (hnot j) hxj hxa with ⟨b, hb, hxb⟩ | ⟨b, c, hbc, hxb, hxc⟩
    · exact mem_iUnion₂.2 ⟨(j, b), (hS _).2 ⟨rfl, hb⟩, hxb⟩
    · exact (hx j b c hbc ⟨hxb, hxc⟩).elim
  rw [← setIntegral_congr_set hae]
  refine (TauCeti.MeasureTheory.integral_biUnion_finset₀ S ?_
    (fun p _ ↦ (isClosed_closedInterior _).measurableSet.nullMeasurableSet)
    (hg.mono_set hsub)).symm
  rintro ⟨j, b⟩ hp ⟨j', b'⟩ hp' hne
  obtain ⟨rfl, hF⟩ := (hS _).1 hp
  exact h.euclideanHausdorffMeasure_inter_faceOpposite_eq_zero hne ((hS _).1 hp').1 hF

end IsRefinement

end TauCeti.SimplicialMesh
