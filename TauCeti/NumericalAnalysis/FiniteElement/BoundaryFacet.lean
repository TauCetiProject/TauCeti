/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.Mesh
import TauCeti.Analysis.Convex.Combination
import TauCeti.Analysis.Convex.Topology
import TauCeti.Analysis.Normed.Affine.Generic
import TauCeti.Analysis.Normed.Affine.Simplex
import TauCeti.LinearAlgebra.AffineSpace.Basis
import TauCeti.LinearAlgebra.AffineSpace.Simplex.AffineBasis
import TauCeti.Topology.Frontier
import Mathlib.LinearAlgebra.AffineSpace.Simplex.Centroid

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
(`TauCeti.SimplicialMesh.exists_isBoundaryFacet_of_mem_frontier`) is global. A cell sharing a facet
with another lies, near a point of the relative interior of that facet, on the other side of the
facet's hyperplane, so such a point is an interior point of the mesh region. If a frontier point
avoided every closed boundary facet, a segment from a nearby point outside the region to a nearby
interior point would enter the region at a frontier point; choosing the segment to avoid the faces
of codimension two, that entry point lies in the relative interior of a facet of some cell, which
is either a boundary facet or a shared one, and neither is possible.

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

open Set Module Filter Topology

namespace TauCeti

namespace SimplicialMesh

variable {d : ℕ} (M : SimplicialMesh d)

/-! ### Barycentric coordinates of the cells -/

/-- The vertices of each cell of a mesh of `ℝᵈ` span it. -/
private theorem affineSpan_cell_eq_top (i : Fin M.numCells) :
    affineSpan ℝ (range (M.cell i).points) = ⊤ :=
  (M.cell i).affineSpan_eq_top finrank_euclideanSpace_fin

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

/-- A point with nonpositive `j`-th coordinate in an affine basis is a convex combination of a
point `v` with negative `j`-th coordinate and of the basis points other than the `j`-th one, as
soon as the explicit weights are nonnegative. -/
private theorem mem_of_coord_nonpos {ι E : Type*} [Finite ι] [AddCommGroup E] [Module ℝ E]
    (b : AffineBasis ι ℝ E) {s : Set E} (hs : Convex ℝ s) {j : ι} {v y : E}
    (hv : v ∈ s) (hb : ∀ l, l ≠ j → b l ∈ s) (hfv : b.coord j v < 0) (hfy : b.coord j y ≤ 0)
    (hμ : ∀ l, l ≠ j → 0 ≤ b.coord l y - b.coord j y / b.coord j v * b.coord l v) : y ∈ s := by
  classical
  have := Fintype.ofFinite ι
  set c := b.coord j y / b.coord j v
  set μ : ι → ℝ := fun l => b.coord l y - c * b.coord l v
  have hc : 0 ≤ c := div_nonneg_of_nonpos hfy hfv.le
  have hμj : μ j = 0 := by
    simp only [μ, c]
    rw [div_mul_cancel₀ _ hfv.ne, sub_self]
  have hsumμ : ∑ l, μ l = 1 - c := by
    simp only [μ, Finset.sum_sub_distrib, ← Finset.mul_sum, b.sum_coord_apply_eq_one, mul_one]
  have hcombμ : ∑ l, μ l • b l = y - c • v := by
    simp only [μ, sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum,
      b.linear_combination_coord_eq_self]
  -- `y = c • v + ∑ μ_l • b l`, with `v` in place of the `j`-th basis point.
  have hwt : ∀ l ∈ Finset.univ, 0 ≤ Function.update μ j c l := fun l _ => by
    by_cases hl : l = j
    · rw [hl, Function.update_self]
      exact hc
    · rw [Function.update_of_ne hl]
      exact hμ l hl
  have hz : ∀ l ∈ Finset.univ, Function.update (⇑b) j v l ∈ s := fun l _ => by
    by_cases hl : l = j
    · simpa [hl] using hv
    · simpa [hl] using hb l hl
  have hrest : ∀ g : ι → ℝ, g j = 0 → ∑ l ∈ Finset.univ \ {j}, g l = ∑ l, g l := fun g hg => by
    rw [Finset.sdiff_singleton_eq_erase, Finset.sum_erase _ hg]
  have hrest' : ∑ l ∈ Finset.univ \ {j}, μ l • b l = ∑ l, μ l • b l := by
    rw [Finset.sdiff_singleton_eq_erase, Finset.sum_erase _ (by rw [hμj, zero_smul])]
  have hsum : ∑ l, Function.update μ j c l = 1 := by
    rw [Finset.sum_update_of_mem (Finset.mem_univ j), hrest μ hμj, hsumμ]
    ring
  have hcomb : ∑ l, Function.update μ j c l • Function.update (⇑b) j v l = y := by
    have hfun : (fun l => Function.update μ j c l • Function.update (⇑b) j v l) =
        Function.update (fun l => μ l • b l) j (c • v) := by
      funext l
      by_cases hl : l = j
      · simp [hl]
      · simp [hl]
    rw [hfun, Finset.sum_update_of_mem (Finset.mem_univ j), hrest', hcombμ]
    abel
  rw [← hcomb]
  exact hs.sum_mem hwt hsum hz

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
  have hlim : Tendsto (fun ε : ℝ => AffineMap.lineMap w q ε) (𝓝[>] 0) (𝓝 w) := by
    have h := (AffineMap.lineMap_continuous (R := ℝ) (p := w) (q := q)).tendsto 0
    rw [AffineMap.lineMap_apply_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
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
  rw [(M.cell i).interior_closedInterior (M.affineSpan_cell_eq_top i)] at hr
  rw [(M.cell i').interior_closedInterior (M.affineSpan_cell_eq_top i')] at hr'
  exact disjoint_left.mp (M.disjoint_interior hi) hr' hr

/-- A point of the relative interior of a facet that the cell `i` shares with another cell is an
interior point of the mesh region: the other cell lies on the other side of the facet. -/
private theorem mem_interior_domain_of_shared {i i' : Fin M.numCells} {j : Fin (d + 1)}
    (hi : i' ≠ i) (hF : range ((M.cell i).faceOpposite j).points ⊆ range (M.cell i').points)
    {w : EuclideanSpace ℝ (Fin d)} (hwj : (M.bc i).coord j w = 0)
    (hw : ∀ l, l ≠ j → 0 < (M.bc i).coord l w) : w ∈ interior M.domain := by
  set f := (M.bc i).coord j
  have hwi := M.mem_cell_of_coord hwj hw
  have hwi' : w ∈ (M.cell i').closedInterior := by
    have hwF : w ∈ ((M.cell i).faceOpposite j).closedInterior :=
      ((M.cell i).mem_closedInterior_faceOpposite_iff_coord (M.affineSpan_cell_eq_top i) j).mpr
        ⟨M.mem_cell_iff.mp hwi, hwj⟩
    rw [← Affine.Simplex.convexHull_eq_closedInterior] at hwF ⊢
    exact convexHull_mono hF hwF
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
  have hOsub : O ⊆ M.domain := by
    intro y hy
    by_cases hfy : 0 ≤ f y
    · refine M.closedInterior_subset_domain i (M.mem_cell_iff.mpr fun l => ?_)
      by_cases hl : l = j
      · rwa [hl]
      · exact (hy l hl).1.le
    · refine M.closedInterior_subset_domain i' ?_
      exact mem_of_coord_nonpos (M.bc i) (M.cell i').convex_closedInterior
        ((M.cell i').point_mem_closedInterior m) (fun l hl => M.bc_apply i l ▸ hFi' l hl) hfv
        (not_le.mp hfy).le fun l hl => (hy l hl).2.le
  exact mem_interior.mpr ⟨O, hOsub, hO, hwO⟩

/-! ### The frontier of the mesh region -/

/-- Every closed boundary facet lies in the frontier of the mesh region. -/
theorem IsBoundaryFacet.closedInterior_subset_frontier {M : SimplicialMesh d}
    {i : Fin M.numCells} {j : Fin (d + 1)} (hb : M.IsBoundaryFacet i j) :
    ((M.cell i).faceOpposite j).closedInterior ⊆ frontier M.domain := by
  intro x hx
  obtain ⟨hx0, hxj⟩ :=
    ((M.cell i).mem_closedInterior_faceOpposite_iff_coord (M.affineSpan_cell_eq_top i) j).mp hx
  -- The centroid `c` of the facet has positive coordinates off `j`, and the points of the
  -- segment from `x` to `c` other than `x` lie in the relative interior of the facet.
  set c := (M.cell i).faceOppositeCentroid j with hc_def
  have hsum : ∑ _l ∈ ({j}ᶜ : Finset (Fin (d + 1))), ((d : ℝ))⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_compl, Finset.card_singleton, Fintype.card_fin,
      Nat.add_sub_cancel, nsmul_eq_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne d))]
  have hcj : (M.bc i).coord j c = 0 := by
    rw [hc_def, Affine.Simplex.faceOppositeCentroid_eq_affineCombination, ← M.coe_bc]
    exact (M.bc i).coord_apply_combination_of_notMem (by simp) hsum
  have hc : ∀ l, l ≠ j → (M.bc i).coord l c = (d : ℝ)⁻¹ := fun l hl => by
    rw [hc_def, Affine.Simplex.faceOppositeCentroid_eq_affineCombination, ← M.coe_bc]
    exact (M.bc i).coord_apply_combination_of_mem (by simpa using hl) hsum
  have hlim : Tendsto (fun ε : ℝ => AffineMap.lineMap x c ε) (𝓝[>] 0) (𝓝 x) := by
    have h := (AffineMap.lineMap_continuous (R := ℝ) (p := x) (q := c)).tendsto 0
    rw [AffineMap.lineMap_apply_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine isClosed_frontier.mem_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with ε hε
  have hcoord (l : Fin (d + 1)) : (M.bc i).coord l (AffineMap.lineMap x c ε) =
      (1 - ε) * (M.bc i).coord l x + ε * (M.bc i).coord l c := by
    rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring]
  refine M.mem_frontier_of_isBoundaryFacet hb (by rw [hcoord, hxj, hcj]; ring) fun l hl => ?_
  rw [hcoord, hc l hl]
  have : 0 < ε * (d : ℝ)⁻¹ := mul_pos hε.1 (inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d)))
  nlinarith [hx0 l, hε.2]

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

/-- Every point of the frontier of the mesh region lies in a closed boundary facet. -/
theorem exists_isBoundaryFacet_of_mem_frontier {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ frontier M.domain) :
    ∃ i j, M.IsBoundaryFacet i j ∧ x ∈ ((M.cell i).faceOpposite j).closedInterior := by
  by_contra! hno
  -- A ball about `x` misses every closed boundary facet.
  set C := ⋃ (i) (j) (_ : M.IsBoundaryFacet i j), ((M.cell i).faceOpposite j).closedInterior
  have hC : IsClosed C := isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun j =>
    isClosed_iUnion_of_finite fun _ => ((M.cell i).faceOpposite j).isClosed_closedInterior
  have hxC : x ∉ C := by
    simp only [C, mem_iUnion]
    rintro ⟨i, j, hb, hxF⟩
    exact hno i j hb hxF
  obtain ⟨r, hr, hrC⟩ := Metric.isOpen_iff.mp hC.isOpen_compl x hxC
  rw [M.isClosed_domain.frontier_eq] at hx
  -- The ball contains a point `y` outside the region and a nonempty open set of interior points.
  obtain ⟨y, hyB, hyD⟩ : ∃ y ∈ Metric.ball x r, y ∉ M.domain := by
    by_contra! h
    exact hx.2 (mem_interior.mpr ⟨_, h, Metric.isOpen_ball, Metric.mem_ball_self hr⟩)
  have hUne : (Metric.ball x r ∩ interior M.domain).Nonempty := by
    have hcl : x ∈ closure (interior M.domain) := by
      rw [← coe_domainOpens, M.closure_domainOpens]
      exact hx.1
    exact mem_closure_iff.mp hcl _ Metric.isOpen_ball (Metric.mem_ball_self hr)
  obtain ⟨z, ⟨hzB, hzD⟩, hzE⟩ := M.exists_lineMap_notMem_ridgeSet hyD
    (Metric.isOpen_ball.inter isOpen_interior) hUne
  -- The segment from `y` to `z` meets the frontier of the region at a point `w` of the ball.
  have hS : IsPreconnected (AffineMap.lineMap y z '' Icc (0 : ℝ) 1) :=
    isPreconnected_Icc.image _ AffineMap.lineMap_continuous.continuousOn
  obtain ⟨_, ⟨t₀, ht₀, rfl⟩, hwF⟩ := hS.inter_frontier_nonempty (V := M.domain)
      ⟨z, ⟨1, right_mem_Icc.mpr zero_le_one, AffineMap.lineMap_apply_one y z⟩, interior_subset hzD⟩
      ⟨y, ⟨0, left_mem_Icc.mpr zero_le_one, AffineMap.lineMap_apply_zero y z⟩, hyD⟩
  set w := AffineMap.lineMap y z t₀
  have hwB : w ∈ Metric.ball x r := (convex_ball x r).lineMap_mem hyB hzB ht₀
  rw [M.isClosed_domain.frontier_eq] at hwF
  obtain ⟨hwD, hwint⟩ := hwF
  -- In a cell containing `w`, exactly one barycentric coordinate of `w` vanishes.
  obtain ⟨i, hwi⟩ := M.mem_domain.mp hwD
  obtain ⟨j, hj⟩ : ∃ j, (M.bc i).coord j w ≤ 0 := by
    by_contra! h
    exact hwint (interior_mono (M.closedInterior_subset_domain i) (M.mem_interior_cell_iff.mpr h))
  have hwj : (M.bc i).coord j w = 0 := le_antisymm hj (M.mem_cell_iff.mp hwi j)
  have hw : ∀ l, l ≠ j → 0 < (M.bc i).coord l w := fun l hl =>
    (M.mem_cell_iff.mp hwi l).lt_of_ne fun h => hzE t₀ ⟨i, hwi, l, j, hl, h.symm, hwj⟩
  -- The facet of `i` opposite `j` is neither a boundary facet nor shared with another cell.
  by_cases hb : M.IsBoundaryFacet i j
  · refine hrC hwB (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hb, ?_⟩⟩⟩)
    exact ((M.cell i).mem_closedInterior_faceOpposite_iff_coord (M.affineSpan_cell_eq_top i) j).mpr
      ⟨M.mem_cell_iff.mp hwi, hwj⟩
  · simp only [isBoundaryFacet_iff, not_forall, not_not] at hb
    obtain ⟨i', hi', hF⟩ := hb
    exact hwint (M.mem_interior_domain_of_shared hi' hF hwj hw)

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
