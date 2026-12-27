/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.Neighbor
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.Geometry.Euclidean.Volume.MeasureSimplex
import TauCeti.Analysis.Convex.Combination
import TauCeti.Analysis.Convex.Topology
import TauCeti.Geometry.Euclidean.Volume.Simplex

/-!
# Refinements of simplicial meshes

A mesh `M'` is a refinement of a mesh `M` if both cover the same region and every cell of `M'` lies
in a cell of `M` (`TauCeti.SimplicialMesh.IsRefinement`). Meshes produced by bisection or by uniform
subdivision of cells are of this kind, and piecewise polynomials on `M` are then piecewise
polynomials on `M'`. In positive dimension the cell of `M` containing a given cell `K'` of `M'` is
unique; it is the parent of `K'` (`TauCeti.SimplicialMesh.IsRefinement.parent`).

To compare quantities on the two meshes, such as the residual indicators of adaptive finite element
methods, one splits integrals over the cells and the facets of `M` into integrals over those of
`M'`:

* `TauCeti.SimplicialMesh.IsRefinement.sum_setIntegral_closedInterior`: the integral over a cell of
  `M` is the sum of the integrals over its subcells;
* `TauCeti.SimplicialMesh.IsRefinement.neighbor_eq_some_or_exists_subset_faceOpposite`: a facet of
  a cell `K'` of `M'` either separates `K'` from a cell with the same parent, or it lies in a facet
  of the parent, with the same outward unit normal and with matching neighbours;
* `TauCeti.SimplicialMesh.IsRefinement.sum_setIntegral_faceOpposite`: the integral over a facet of
  a cell of `M` is the sum of the integrals over the facets of its subcells that lie in it.

The second statement needs no combinatorial description of the refinement. The centroid of a facet
of `K'` lies in the open parent or on its boundary. In the first case the cell across the facet has
the same parent. In the second case the whole facet lies in the facet of the parent containing the
centroid.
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

namespace IsRefinement

variable {M M' M'' : SimplicialMesh d}

/-- A mesh refines itself. -/
@[refl]
theorem refl (M : SimplicialMesh d) : M.IsRefinement M :=
  ⟨rfl, fun i ↦ ⟨i, subset_rfl⟩⟩

/-- A refinement of a refinement is a refinement. -/
theorem trans (h : M.IsRefinement M') (h' : M'.IsRefinement M'') : M.IsRefinement M'' where
  domain_eq := h'.domain_eq.trans h.domain_eq
  exists_closedInterior_subset l :=
    let ⟨j, hj⟩ := h'.exists_closedInterior_subset l
    let ⟨i, hi⟩ := h.exists_closedInterior_subset j
    ⟨i, hj.trans hi⟩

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
theorem parent_refl (i : Fin M.numCells) : (IsRefinement.refl M).parent i = i :=
  (parent_eq_iff _).2 subset_rfl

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
the integrals over the cells of the refinement that it contains. -/
theorem sum_setIntegral_closedInterior (h : M.IsRefinement M') {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {i : Fin M.numCells} {f : EuclideanSpace ℝ (Fin d) → F}
    (hf : IntegrableOn f (M.cell i).closedInterior) :
    ∑ j with h.parent j = i, ∫ x in (M'.cell j).closedInterior, f x =
      ∫ x in (M.cell i).closedInterior, f x := by
  -- The subcells cover the cell and overlap only in null sets.
  have hsub : ⋃ j : {j // h.parent j = i}, (M'.cell j).closedInterior ⊆
      (M.cell i).closedInterior := iUnion_subset fun j ↦ h.parent_eq_iff.1 j.property
  have hcov : (M.cell i).closedInterior ⊆
      ⋃ j : {j // h.parent j = i}, (M'.cell j).closedInterior := fun x hx ↦
    let ⟨j, hj, hxj⟩ := h.exists_parent_eq_and_mem_closedInterior hx
    mem_iUnion.2 ⟨⟨j, hj⟩, hxj⟩
  rw [← hsub.antisymm hcov, integral_iUnion_ae
    (s := fun j : {j // h.parent j = i} ↦ (M'.cell j).closedInterior)
    (fun j ↦ (M'.cell j).isClosed_closedInterior.measurableSet.nullMeasurableSet)
    (fun j j' hjj' ↦ M'.pairwise_aedisjoint_closedInterior (Subtype.val_injective.ne hjj'))
    (hf.mono_set hsub), tsum_fintype,
    Finset.sum_subtype _ (p := fun j ↦ h.parent j = i) (by simp)]

/-- A closed facet has positive measure. -/
private theorem euclideanHausdorffMeasure_faceOpposite_ne_zero
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (a : Fin (d + 1)) :
    (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) (K.faceOpposite a).closedInterior ≠ 0 := by
  intro h
  have := (K.faceOpposite a).volume_pos
  rw [volume_eq_euclideanHausdorffMeasure_real_closedInterior, measureReal_def, h,
    ENNReal.toReal_zero] at this
  exact this.false

private theorem faceOppositeCentroid_mem_closedInterior_faceOpposite
    (M : SimplicialMesh d) (i : Fin M.numCells) (a : Fin (d + 1)) :
    (M.cell i).faceOppositeCentroid a ∈ ((M.cell i).faceOpposite a).closedInterior := by
  have hc := (M.cell i).coord_affineBasis_faceOppositeCentroid (M.affineSpan_cell_eq_top i) a
  refine ((M.cell i).mem_closedInterior_faceOpposite_iff_coord (M.affineSpan_cell_eq_top i) a).2
    ⟨fun j ↦ ?_, by rw [hc, ite_eq_left rfl]⟩
  rw [hc]
  split_ifs <;> positivity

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
    (hF (faceOppositeCentroid_mem_closedInterior_faceOpposite M' _ b))
  have h₂ := facetNormal_eq_of_faceOppositeCentroid_mem (h.parent_eq_iff.1 hj')
    (hF (M'.closedInterior_faceOpposite_eq_of_neighborFacet_eq_some hp ▸
      faceOppositeCentroid_mem_closedInterior_faceOpposite M' _ b'))
  rw [M'.facetNormal_eq_neg_of_neighborFacet_eq_some hp, h₁] at h₂
  have hν := (M.cell (h.parent j)).norm_facetNormal a
  have h₃ := congrArg (inner ℝ ((M.cell (h.parent j)).facetNormal a)) h₂
  rw [inner_neg_right, real_inner_self_eq_norm_sq, hν] at h₃
  norm_num at h₃

/-- If a facet of the cell `j` of a refinement lies in a facet of its parent, then the parent of
the cell across the first is the cell across the second. -/
private theorem map_parent_neighbor_eq (h : M.IsRefinement M') {j : Fin M'.numCells}
    {b a : Fin (d + 1)} (hF : ((M'.cell j).faceOpposite b).closedInterior ⊆
      ((M.cell (h.parent j)).faceOpposite a).closedInterior) :
    (M'.neighbor j b).map h.parent = M.neighbor (h.parent j) a := by
  have hpos := euclideanHausdorffMeasure_faceOpposite_ne_zero (M'.cell j) b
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
  have hw := faceOppositeCentroid_mem_closedInterior_faceOpposite M' j b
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
    have hi := M.affineSpan_cell_eq_top i
    have hnn := ((M.cell i).mem_closedInterior_iff_coord_nonneg hi).1 hwi
    rw [(M.cell i).interior_closedInterior hi, (M.cell i).mem_interior_iff_coord_pos hi] at hint
    push Not at hint
    obtain ⟨a, ha⟩ := hint
    have hwa := ((M.cell i).mem_closedInterior_faceOpposite_iff_coord hi a).2
      ⟨hnn, ha.antisymm (hnn a)⟩
    have hF := closedInterior_faceOpposite_subset_of_faceOppositeCentroid_mem
      (h.closedInterior_subset_parent j) hwa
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
  · have hbb' : b ≠ b' := fun hb ↦ hp (by rw [hb])
    refine measure_mono_null (fun x hx ↦ ?_)
      ((M'.cell j').euclideanHausdorffMeasure_setOf_coord_eq_zero_and_coord_eq_zero
        (M'.affineSpan_cell_eq_top j') hbb')
    exact ⟨(M'.cell j').coord_affineBasis_eq_zero_of_mem_closedInterior_faceOpposite _ hx.1,
      (M'.cell j').coord_affineBasis_eq_zero_of_mem_closedInterior_faceOpposite _ hx.2⟩
  · refine measure_mono_null (inter_subset_inter_right _
      ((M'.cell j').closedInterior_faceOpposite_subset_closedInterior b')) ?_
    exact (M'.neighbor_eq_some_or_euclideanHausdorffMeasure_inter_eq_zero hne b).resolve_left
      fun hn ↦ h.parent_ne_of_neighbor_eq_some hn hF hj

/-- A point of a facet of the cell `i` that lies in the subcell `j` lies in a facet of `j` that is
contained in the facet of `i`, or in two different facets of `j`. -/
private theorem exists_mem_faceOpposite_or (h : M.IsRefinement M') {j : Fin M'.numCells}
    {a : Fin (d + 1)} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ ((M.cell (h.parent j)).faceOpposite a).closedInterior)
    (hxj : x ∈ (M'.cell j).closedInterior) :
    (∃ b, ((M'.cell j).faceOpposite b).closedInterior ⊆
        ((M.cell (h.parent j)).faceOpposite a).closedInterior ∧
      x ∈ ((M'.cell j).faceOpposite b).closedInterior) ∨
    ∃ b c, b ≠ c ∧ ((M'.cell j).affineBasis (M'.affineSpan_cell_eq_top j)).coord b x = 0 ∧
      ((M'.cell j).affineBasis (M'.affineSpan_cell_eq_top j)).coord c x = 0 := by
  have hi := M.affineSpan_cell_eq_top (h.parent j)
  have hj := M'.affineSpan_cell_eq_top j
  set ω := ((M'.cell j).affineBasis hj).coord
  set φ := ((M.cell (h.parent j)).affineBasis hi).coord a
  have hsub := h.closedInterior_subset_parent j
  have hφ (l : Fin (d + 1)) : 0 ≤ φ ((M'.cell j).points l) :=
    ((M.cell _).mem_closedInterior_iff_coord_nonneg hi).1
      (hsub ((M'.cell j).point_mem_closedInterior l)) a
  have hsum (y : EuclideanSpace ℝ (Fin d)) : φ y = ∑ l, ω l y * φ ((M'.cell j).points l) := by
    conv_lhs => rw [← (M'.cell j).affineCombination_coord_affineBasis hj y]
    rw [Finset.map_affineCombination _ _ _ (AffineBasis.sum_coord_apply_eq_one _ _),
      Finset.affineCombination_eq_linear_combination _ _ _ (AffineBasis.sum_coord_apply_eq_one _ _)]
    rfl
  have hωx := ((M'.cell j).mem_closedInterior_iff_coord_nonneg hj).1 hxj
  -- At `x` the weights of the vertices off the facet of `i` vanish.
  have hzero (l : Fin (d + 1)) (hl : φ ((M'.cell j).points l) ≠ 0) : ω l x = 0 :=
    (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦ mul_nonneg (hωx l) (hφ l)).1
      ((hsum x).symm.trans (((M.cell _).mem_closedInterior_faceOpposite_iff_coord hi a).1 hx).2)
        l (Finset.mem_univ l))).resolve_right hl
  -- Some vertex of `j` lies off the facet of `i`, since `j` has interior points.
  obtain ⟨b, hb⟩ : ∃ b, φ ((M'.cell j).points b) ≠ 0 := by
    by_contra! h0
    obtain ⟨y, hy⟩ := (M'.cell j).interior_closedInterior_nonempty finrank_euclideanSpace_fin
    have hy' := interior_mono hsub hy
    rw [(M.cell _).interior_closedInterior hi, (M.cell _).mem_interior_iff_coord_pos hi] at hy'
    exact (hy' a).ne' ((hsum y).trans (Finset.sum_eq_zero fun l _ ↦ by rw [h0 l, mul_zero]))
  by_cases hc : ∃ c, b ≠ c ∧ φ ((M'.cell j).points c) ≠ 0
  · obtain ⟨c, hbc, hc⟩ := hc
    exact .inr ⟨b, c, hbc, hzero b hb, hzero c hc⟩
  · push Not at hc
    refine .inl ⟨b, ?_, ((M'.cell j).mem_closedInterior_faceOpposite_iff_coord hj b).2
      ⟨hωx, hzero b hb⟩⟩
    rw [← ((M'.cell j).faceOpposite b).convexHull_eq_closedInterior, range_faceOpposite_points]
    refine convexHull_min ?_ (convex_closedInterior _)
    rintro _ ⟨l, hl, rfl⟩
    exact ((M.cell _).mem_closedInterior_faceOpposite_iff_coord hi a).2
      ⟨((M.cell _).mem_closedInterior_iff_coord_nonneg hi).1
        (hsub ((M'.cell j).point_mem_closedInterior l)), hc l (Ne.symm hl)⟩

open Classical in
/-- **Integration over a refined facet.** The integral over the facet of the cell `i` opposite `a`
is the sum of the integrals over the facets of the subcells of `i` that lie in it. -/
theorem sum_setIntegral_faceOpposite (h : M.IsRefinement M') {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {i : Fin M.numCells} {a : Fin (d + 1)} {g : EuclideanSpace ℝ (Fin d) → F}
    (hg : IntegrableOn g ((M.cell i).faceOpposite a).closedInterior μHE[d - 1]) :
    ∑ p : Fin M'.numCells × Fin (d + 1) with h.parent p.1 = i ∧
        ((M'.cell p.1).faceOpposite p.2).closedInterior ⊆
          ((M.cell i).faceOpposite a).closedInterior,
      ∫ x in ((M'.cell p.1).faceOpposite p.2).closedInterior, g x ∂μHE[d - 1] =
        ∫ x in ((M.cell i).faceOpposite a).closedInterior, g x ∂μHE[d - 1] := by
  let S := {p : Fin M'.numCells × Fin (d + 1) // h.parent p.1 = i ∧
    ((M'.cell p.1).faceOpposite p.2).closedInterior ⊆ ((M.cell i).faceOpposite a).closedInterior}
  have hsub : ⋃ p : S, ((M'.cell p.val.1).faceOpposite p.val.2).closedInterior ⊆
      ((M.cell i).faceOpposite a).closedInterior := iUnion_subset fun p ↦ p.property.2
  -- Almost no point of the facet lies in two different facets of a subcell.
  have hnull : ∀ᵐ x ∂μHE[d - 1], ∀ (j : Fin M'.numCells) (b c : Fin (d + 1)), b ≠ c →
      ¬(((M'.cell j).affineBasis (M'.affineSpan_cell_eq_top j)).coord b x = 0 ∧
        ((M'.cell j).affineBasis (M'.affineSpan_cell_eq_top j)).coord c x = 0) := by
    simp only [ae_all_iff]
    exact fun j b c hbc ↦ ae_iff.2 (by
      simpa only [not_not] using
        (M'.cell j).euclideanHausdorffMeasure_setOf_coord_eq_zero_and_coord_eq_zero
          (M'.affineSpan_cell_eq_top j) hbc)
  have hae : (⋃ p : S, ((M'.cell p.val.1).faceOpposite p.val.2).closedInterior) =ᵐ[μHE[d - 1]]
      ((M.cell i).faceOpposite a).closedInterior := by
    refine hsub.eventuallySubset.antisymm ?_
    filter_upwards [hnull] with x hx hxa
    obtain ⟨j, rfl, hxj⟩ := h.exists_parent_eq_and_mem_closedInterior
      ((M.cell i).closedInterior_faceOpposite_subset_closedInterior a hxa)
    rcases h.exists_mem_faceOpposite_or hxa hxj with ⟨b, hb, hxb⟩ | ⟨b, c, hbc, h0⟩
    · exact mem_iUnion.2 ⟨⟨(j, b), rfl, hb⟩, hxb⟩
    · exact (hx j b c hbc h0).elim
  rw [Finset.sum_subtype _ (p := fun p : Fin M'.numCells × Fin (d + 1) ↦ h.parent p.1 = i ∧
    ((M'.cell p.1).faceOpposite p.2).closedInterior ⊆
      ((M.cell i).faceOpposite a).closedInterior) (by simp), ← tsum_fintype (L := .unconditional _),
    ← integral_iUnion_ae
      (s := fun p : S ↦ ((M'.cell p.val.1).faceOpposite p.val.2).closedInterior)
      (fun p ↦ (isClosed_closedInterior _).measurableSet.nullMeasurableSet) ?_ (hg.mono_set hsub)]
  · exact setIntegral_congr_set hae
  · intro ⟨⟨j, b⟩, hj, hF⟩ ⟨⟨j', b'⟩, hj', _⟩ hne
    subst hj
    exact h.euclideanHausdorffMeasure_inter_faceOpposite_eq_zero
      (fun hp ↦ hne (Subtype.ext hp)) hj' hF

end IsRefinement

end TauCeti.SimplicialMesh
