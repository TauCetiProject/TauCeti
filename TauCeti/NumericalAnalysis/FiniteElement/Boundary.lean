/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.AffineSpace.Simplex.AffineBasis
public import TauCeti.NumericalAnalysis.FiniteElement.Mesh
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.LinearAlgebra.AffineSpace.Simplex.Centroid
import TauCeti.Analysis.Normed.Affine.Generic
import TauCeti.Analysis.Normed.Affine.Simplex
import TauCeti.Geometry.Euclidean.Simplex.Basic
import TauCeti.LinearAlgebra.AffineSpace.AffineMap
import TauCeti.LinearAlgebra.AffineSpace.Basis
import TauCeti.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.Topology.Path.Basic

/-!
# Boundary facets of simplicial meshes

For a conforming simplicial mesh `M` in positive dimension `d`, a **boundary facet** of `M` is a
facet `K.faceOpposite r` of a cell `K = M.cell i` whose vertices are not all vertices of any
other cell of `M` (`TauCeti.SimplicialMesh.IsBoundaryFacet`). By conformity and disjointness of
open cells:

* a point of an open facet (barycentric coordinate `r` equal to `0` and all others positive) lies in
  `interior M.domain` when the facet is shared with another cell, and lies on `frontier M.domain`
  with an explicit flat-boundary ball neighbourhood when it is a boundary facet
  (`TauCeti.SimplicialMesh.exists_ball_flat_boundary_of_isBoundaryFacet`);
* consequently a facet is a boundary facet if and only if its closed simplex is contained in
  `frontier M.domain` (`TauCeti.SimplicialMesh.closedInterior_faceOpposite_subset_frontier_iff`),
  and `frontier M.domain` is the union of the closed boundary facets
  (`TauCeti.SimplicialMesh.frontier_domain_eq_biUnion_isBoundaryFacet`).

## References

* A. Ern and J.-L. Guermond, *Finite Elements I: Approximation and Interpolation*, Springer,
  2021, Definition 8.11 and Theorem 18.8.
* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Springer, 2008, Section 3.3.
-/

public section

noncomputable section

namespace TauCeti.SimplicialMesh

open Affine Metric Set Filter TopologicalSpace
open scoped InnerProductSpace Topology

section Barycentric

variable {d : ℕ}

private theorem cellSpan (K : Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    affineSpan ℝ (range K.points) = ⊤ :=
  K.affineSpan_eq_top finrank_euclideanSpace_fin

/-- The affine basis formed by the vertices of a `d`-simplex in `EuclideanSpace ℝ (Fin d)`. -/
private abbrev cellBasis (K : Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    AffineBasis (Fin (d + 1)) ℝ (EuclideanSpace ℝ (Fin d)) :=
  K.affineBasis (cellSpan K)

end Barycentric

section BoundaryFacet

variable {d : ℕ} [NeZero d] (M : SimplicialMesh d)

/-- The facet opposite vertex `r` of cell `i` is a **boundary facet** of `M` when its vertices are
not all vertices of any other cell of `M`. -/
def IsBoundaryFacet (i : Fin M.numCells) (r : Fin (d + 1)) : Prop :=
  ∀ j, j ≠ i → ¬ range ((M.cell i).faceOpposite r).points ⊆ range (M.cell j).points

theorem isBoundaryFacet_iff (i : Fin M.numCells) (r : Fin (d + 1)) :
    M.IsBoundaryFacet i r ↔
      ∀ j, j ≠ i → ¬ range ((M.cell i).faceOpposite r).points ⊆ range (M.cell j).points :=
  (Iff.rfl)

/-- Every facet of a single-cell mesh is a boundary facet. -/
theorem isBoundaryFacet_of_subsingleton [Subsingleton (Fin M.numCells)]
    (i : Fin M.numCells) (r : Fin (d + 1)) : M.IsBoundaryFacet i r :=
  fun j hij _ => hij (Subsingleton.elim j i)

/-- If a point with positive barycentric coordinates away from `r` in cell `i` also lies in cell
`j`, then every vertex of the facet opposite `r` of cell `i` is a vertex of cell `j`. -/
private theorem subset_range_points_of_mem_closedInterior_of_coord_pos {i j : Fin M.numCells}
    {r : Fin (d + 1)} {y : EuclideanSpace ℝ (Fin d)}
    (hyi : y ∈ (M.cell i).closedInterior) (hyj : y ∈ (M.cell j).closedInterior)
    (hypos : ∀ s ≠ r, 0 < (cellBasis (M.cell i)).coord s y) :
    range ((M.cell i).faceOpposite r).points ⊆ range (M.cell j).points := by
  have hy_span : y ∈ affineSpan ℝ (range (M.cell i).points ∩ range (M.cell j).points) := by
    have hmem : y ∈ convexHull ℝ (range (M.cell i).points ∩ range (M.cell j).points) := by
      rw [← M.conforming i j]
      exact ⟨hyi, hyj⟩
    exact convexHull_subset_affineSpan _ hmem
  have hsub : range (M.cell i).points ∩ range (M.cell j).points =
      (cellBasis (M.cell i)) '' {s | (M.cell i).points s ∈ range (M.cell j).points} := by
    ext p
    simp only [mem_inter_iff, mem_range, mem_image, mem_ofPred_eq, Simplex.coe_affineBasis]
    exact ⟨fun ⟨⟨s, hs⟩, hp⟩ => ⟨s, hs ▸ hp, hs⟩, fun ⟨s, hs, hp⟩ => ⟨⟨s, hp⟩, hp ▸ hs⟩⟩
  rw [hsub, AffineBasis.mem_affineSpan_image_iff] at hy_span
  rw [Simplex.range_faceOpposite_points]
  rintro - ⟨s, hs, rfl⟩
  by_contra hnot
  exact (hypos s hs).ne' (hy_span s hnot)

/-- A facet is a boundary facet if and only if no other closed cell contains the closed facet. -/
theorem isBoundaryFacet_iff_forall_not_subset_closedInterior (i : Fin M.numCells)
    (r : Fin (d + 1)) :
    M.IsBoundaryFacet i r ↔
      ∀ j, j ≠ i → ¬ ((M.cell i).faceOpposite r).closedInterior ⊆ (M.cell j).closedInterior := by
  constructor
  · intro h j hij hsub
    let c := (M.cell i).faceOppositeCentroid r
    have hc_mem : c ∈ ((M.cell i).faceOpposite r).closedInterior :=
      (M.cell i).faceOppositeCentroid_mem_closedInterior_faceOpposite r
    have hc_cell : c ∈ (M.cell i).closedInterior :=
      (M.cell i).closedInterior_faceOpposite_subset_closedInterior r hc_mem
    have hc_pos : ∀ s ≠ r, 0 < (cellBasis (M.cell i)).coord s c := fun s hs =>
      (M.cell i).coord_faceOppositeCentroid_pos (cellSpan _) r hs
    exact h j hij
      (subset_range_points_of_mem_closedInterior_of_coord_pos M hc_cell (hsub hc_mem) hc_pos)
  · intro h j hij hsub
    apply h j hij
    rw [← ((M.cell i).faceOpposite r).convexHull_eq_closedInterior,
      ← (M.cell j).convexHull_eq_closedInterior]
    exact convexHull_mono hsub

/-- On a facet shared with another cell `j ≠ i`, the opposite vertex `bj r'` lies on the negative
side of `cell i`'s `r`-th coordinate. -/
private theorem sharedFacet_coord_opposite_neg {i j : Fin M.numCells} (hij : j ≠ i)
    {r r' : Fin (d + 1)} {y : EuclideanSpace ℝ (Fin d)}
    (hyr : (cellBasis (M.cell i)).coord r y = 0)
    (hypos : ∀ s ≠ r, 0 < (cellBasis (M.cell i)).coord s y)
    (hyj_r' : (cellBasis (M.cell j)).coord r' y = 0)
    (hyj_pos : ∀ t ≠ r', 0 < (cellBasis (M.cell j)).coord t y)
    (hc_ne : (cellBasis (M.cell i)).coord r ((M.cell j).points r') ≠ 0) :
    (cellBasis (M.cell i)).coord r ((M.cell j).points r') < 0 := by
  refine lt_of_le_of_ne (le_of_not_gt fun hc_pos => ?_) hc_ne
  obtain ⟨δ, hδ, hball⟩ := (M.cell i).exists_ball_coord_pos _ r hypos
  have hcont : Continuous fun t : ℝ => AffineMap.lineMap y ((M.cell j).points r') t := by fun_prop
  have h1 : {t : ℝ | AffineMap.lineMap y ((M.cell j).points r') t ∈ ball y δ} ∈ 𝓝[>] 0 :=
    nhdsWithin_le_nhds ((isOpen_ball.preimage hcont).mem_nhds (by simp [hδ]))
  have h2 : {t : ℝ | t < 1} ∈ 𝓝[>] (0 : ℝ) := nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  obtain ⟨t, ⟨ht_ball, ht_lt1⟩, ht0⟩ :=
    Filter.nonempty_of_mem (Filter.inter_mem (Filter.inter_mem h1 h2) self_mem_nhdsWithin)
  have ht0' : 0 < t := ht0
  have ht_lt1' : t < 1 := ht_lt1
  let z := AffineMap.lineMap y ((M.cell j).points r') t
  have hzi : z ∈ (M.cell i).interior :=
    ((M.cell i).mem_interior_iff_forall_coord_pos _).2 fun s => by
      by_cases hsr : s = r
      · subst hsr
        rw [((cellBasis (M.cell i)).coord s).apply_lineMap, hyr, AffineMap.lineMap_apply_ring']
        nlinarith
      · exact hball z ht_ball s hsr
  have hzj : z ∈ (M.cell j).interior :=
    ((M.cell j).mem_interior_iff_forall_coord_pos _).2 fun u => by
    rw [((cellBasis (M.cell j)).coord u).apply_lineMap]
    by_cases hur' : u = r'
    · subst hur'
      have h1u := (M.cell j).coord_affineBasis_points_self (cellSpan _) u
      rw [hyj_r', h1u, AffineMap.lineMap_apply_ring']
      linarith
    · have h0u := (M.cell j).coord_affineBasis_points_of_ne (cellSpan _) hur'
      rw [h0u, AffineMap.lineMap_apply_ring']
      have := hyj_pos u hur'
      nlinarith
  exact Set.disjoint_left.1 (M.disjoint_interior hij.symm) hzi hzj

/-- If a facet is shared with another cell, every open-facet point lies in `interior M.domain`. -/
private theorem mem_interior_domain_of_not_isBoundaryFacet {i : Fin M.numCells} {r : Fin (d + 1)}
    (hnot : ¬ M.IsBoundaryFacet i r) {y : EuclideanSpace ℝ (Fin d)}
    (hyr : (cellBasis (M.cell i)).coord r y = 0)
    (hypos : ∀ s ≠ r, 0 < (cellBasis (M.cell i)).coord s y) :
    y ∈ interior M.domain := by
  rw [isBoundaryFacet_iff] at hnot
  push Not at hnot
  obtain ⟨j, hij, hsub⟩ := hnot
  obtain ⟨r', heq⟩ :=
    Simplex.exists_range_faceOpposite_points_eq_of_subset (M.cell i) (M.cell j) hsub
  have hrel := Simplex.coord_eq_mul_coord_of_range_faceOpposite_eq (cellSpan _) (cellSpan _) heq
  have hyj_r' :=
    (Simplex.coord_eq_zero_iff_of_range_faceOpposite_eq (cellSpan _) (cellSpan _) heq y).2 hyr
  have hc_ne := Simplex.coord_points_ne_zero_of_range_faceOpposite_eq (cellSpan _) (cellSpan _) heq
  have hyj_pos : ∀ t ≠ r', 0 < (cellBasis (M.cell j)).coord t y := fun t ht =>
    Simplex.coord_pos_of_range_faceOpposite_eq (cellSpan _) (cellSpan _) heq hyr hypos ht
  have hc_neg := sharedFacet_coord_opposite_neg M hij hyr hypos hyj_r' hyj_pos hc_ne
  obtain ⟨δ₁, hδ₁, hball₁⟩ := (M.cell i).exists_ball_coord_pos _ r hypos
  obtain ⟨δ₂, hδ₂, hball₂⟩ := (M.cell j).exists_ball_coord_pos _ r' hyj_pos
  refine mem_interior.2 ⟨ball y (min δ₁ δ₂), fun z hz => ?_, isOpen_ball,
    mem_ball_self (lt_min hδ₁ hδ₂)⟩
  have hz₁ : z ∈ ball y δ₁ := (ball_subset_ball (min_le_left _ _)) hz
  have hz₂ : z ∈ ball y δ₂ := (ball_subset_ball (min_le_right _ _)) hz
  rcases le_total 0 ((cellBasis (M.cell i)).coord r z) with hle | hge
  · refine M.closedInterior_subset_domain i
      (((M.cell i).mem_closedInterior_iff_forall_coord_nonneg (cellSpan _)).2 fun s => ?_)
    exact if hs : s = r then hs ▸ hle else (hball₁ z hz₁ s hs).le
  · refine M.closedInterior_subset_domain j
      (((M.cell j).mem_closedInterior_iff_forall_coord_nonneg (cellSpan _)).2 fun t => ?_)
    by_cases ht : t = r'
    · subst ht
      have hprod : (cellBasis (M.cell i)).coord r ((M.cell j).points t) *
          (cellBasis (M.cell j)).coord t z ≤ 0 := hrel z ▸ hge
      exact nonneg_of_mul_nonpos_right hprod hc_neg
    · exact (hball₂ z hz₂ t ht).le

/-- An open-facet point `y` on a boundary facet has a ball disjoint from all other closed cells. -/
private theorem exists_ball_disjoint_other_cells {i : Fin M.numCells} {r : Fin (d + 1)}
    (hbf : M.IsBoundaryFacet i r) {y : EuclideanSpace ℝ (Fin d)}
    (hyi : y ∈ (M.cell i).closedInterior) (hypos : ∀ s ≠ r, 0 < (cellBasis (M.cell i)).coord s y) :
    ∃ δ' > 0, ∀ j ≠ i, Disjoint (ball y δ') (M.cell j).closedInterior := by
  classical
  let S : Finset (Fin M.numCells) := Finset.univ.filter (· ≠ i)
  have hopen : IsOpen (⋂ j ∈ S, ((M.cell j).closedInterior)ᶜ) :=
    isOpen_biInter_finset fun j _ => (M.cell j).isClosed_closedInterior.isOpen_compl
  have hymem : y ∈ ⋂ j ∈ S, ((M.cell j).closedInterior)ᶜ := by
    refine mem_iInter₂.2 fun j hj hyj => ?_
    exact hbf j (Finset.mem_filter.1 hj).2
      (subset_range_points_of_mem_closedInterior_of_coord_pos M hyi hyj hypos)
  obtain ⟨δ', hδ', hsub⟩ := Metric.mem_nhds_iff.1 (hopen.mem_nhds hymem)
  refine ⟨δ', hδ', fun j hji => Set.disjoint_left.2 fun z hz => ?_⟩
  exact mem_iInter₂.1 (hsub hz) j (Finset.mem_filter.2 ⟨Finset.mem_univ j, hji⟩)

/-- At an open-facet point `y` of a boundary facet, there exist a nonzero inward normal `ν` and a
radius `δ > 0` such that `B(y, δ) ∩ {⟪ν, z - y⟫ ≥ 0}` lies in the cell,
`B(y, δ) ∩ {⟪ν, z - y⟫ > 0}` lies in `M.domainOpens`, and `B(y, δ) ∩ {⟪ν, z - y⟫ < 0}` misses
`M.domain`. -/
theorem exists_ball_flat_boundary_of_isBoundaryFacet {i : Fin M.numCells} {r : Fin (d + 1)}
    (hbf : M.IsBoundaryFacet i r) {y : EuclideanSpace ℝ (Fin d)}
    (hyr : ((M.cell i).affineBasis
      ((M.cell i).affineSpan_eq_top finrank_euclideanSpace_fin)).coord r y = 0)
    (hypos : ∀ s ≠ r, 0 < ((M.cell i).affineBasis
      ((M.cell i).affineSpan_eq_top finrank_euclideanSpace_fin)).coord s y) :
    ∃ (ν : EuclideanSpace ℝ (Fin d)) (δ : ℝ), ν ≠ 0 ∧ 0 < δ ∧
      (ball y δ ∩ {z | 0 ≤ ⟪ν, z - y⟫_ℝ} ⊆ (M.cell i).closedInterior) ∧
      (ball y δ ∩ {z | 0 < ⟪ν, z - y⟫_ℝ} ⊆
        (M.domainOpens : Set (EuclideanSpace ℝ (Fin d)))) ∧
      (ball y δ ∩ {z | ⟪ν, z - y⟫_ℝ < 0} ⊆ M.domainᶜ) := by
  obtain ⟨ν, hν, hcoord_eq⟩ := (M.cell i).exists_inward_normal_coord _ hyr
  simp_rw [vsub_eq_sub] at hcoord_eq
  have hyi : y ∈ (M.cell i).closedInterior :=
    ((M.cell i).mem_closedInterior_iff_forall_coord_nonneg _).2 fun s =>
      if hs : s = r then hs ▸ hyr.ge else (hypos s hs).le
  obtain ⟨δ₁, hδ₁, hdisj⟩ := exists_ball_disjoint_other_cells M hbf hyi hypos
  obtain ⟨δ₀, hδ₀, hball₀⟩ := (M.cell i).exists_ball_coord_pos _ r hypos
  refine ⟨ν, min δ₀ δ₁, hν, lt_min hδ₀ hδ₁, ?_, ?_, ?_⟩
  · rintro z ⟨hzB, hz0⟩
    refine ((M.cell i).mem_closedInterior_iff_forall_coord_nonneg (cellSpan _)).2 fun s => ?_
    exact if hs : s = r then hs ▸ (hcoord_eq z).symm ▸ hz0
      else (hball₀ z (ball_subset_ball (min_le_left _ _) hzB) s hs).le
  · rintro z ⟨hzB, hz0⟩
    refine M.interior_cell_subset_domainOpens i ?_
    exact ((M.cell i).mem_interior_iff_forall_coord_pos _).2 fun s =>
      if hs : s = r then hs ▸ (hcoord_eq z).symm ▸ hz0
      else hball₀ z (ball_subset_ball (min_le_left _ _) hzB) s hs
  · rintro z ⟨hzB, hz0⟩ hzD
    obtain ⟨j, hzj⟩ := M.mem_domain.1 hzD
    by_cases hji : j = i
    · subst hji
      have hnonneg := ((M.cell j).mem_closedInterior_iff_forall_coord_nonneg (cellSpan _)).1 hzj r
      have hz0' : ⟪ν, z - y⟫_ℝ < 0 := hz0
      rw [hcoord_eq z] at hnonneg
      linarith
    · exact Set.disjoint_left.1 (hdisj j hji) (ball_subset_ball (min_le_right _ _) hzB) hzj

/-- A facet of `M` is a boundary facet if and only if its closed simplex is contained in
`frontier M.domain`. -/
theorem closedInterior_faceOpposite_subset_frontier_iff (i : Fin M.numCells) (r : Fin (d + 1)) :
    ((M.cell i).faceOpposite r).closedInterior ⊆ frontier M.domain ↔ M.IsBoundaryFacet i r := by
  constructor
  · intro hsub
    by_contra hnot
    let c := (M.cell i).faceOppositeCentroid r
    have hc_mem : c ∈ ((M.cell i).faceOpposite r).closedInterior :=
      (M.cell i).faceOppositeCentroid_mem_closedInterior_faceOpposite r
    have hc_int : c ∈ interior M.domain :=
      mem_interior_domain_of_not_isBoundaryFacet M hnot (by simp [c])
        fun s hs => (M.cell i).coord_faceOppositeCentroid_pos (cellSpan _) r hs
    exact (hsub hc_mem).2 hc_int
  · intro hbf x hx
    obtain ⟨y, -, hyr, hypos, htend⟩ := (M.cell i).exists_tendsto_openFacet _ hx
    have hy_front (n : ℕ) : y n ∈ frontier M.domain := by
      obtain ⟨ν, δ, hν, hδ, hcell, -, hcompl⟩ :=
        exists_ball_flat_boundary_of_isBoundaryFacet M hbf (hyr n) (hypos n)
      refine ⟨subset_closure (M.closedInterior_subset_domain i
        (hcell ⟨mem_ball_self hδ, by simp⟩)), fun hint => ?_⟩
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (isOpen_interior.mem_nhds hint)
      have hν_pos : 0 < ‖ν‖ := norm_pos_iff.2 hν
      let t : ℝ := min δ ε / (2 * ‖ν‖)
      have ht_pos : 0 < t := div_pos (lt_min hδ hε) (by positivity)
      let z := y n - t • ν
      have hz_dist : dist z (y n) = min δ ε / 2 := by
        rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg ht_pos.le]
        simp only [t]
        field_simp [hν_pos.ne']
      have hz_ballδ : z ∈ ball (y n) δ := by
        rw [mem_ball, hz_dist]; linarith [min_le_left δ ε, lt_min hδ hε]
      have hz_ballε : z ∈ ball (y n) ε := by
        rw [mem_ball, hz_dist]; linarith [min_le_right δ ε, lt_min hδ hε]
      have hz_inner : ⟪ν, z - y n⟫_ℝ < 0 := by
        rw [sub_sub_cancel_left, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq]
        have : 0 < t * ‖ν‖ ^ 2 := mul_pos ht_pos (sq_pos_of_pos hν_pos)
        linarith
      exact hcompl ⟨hz_ballδ, hz_inner⟩ (interior_subset (hball hz_ballε))
    exact isClosed_frontier.mem_of_tendsto htend (Eventually.of_forall hy_front)

/-- The affine subspace spanned by `p` and fewer than `d` vertices of cell `j` is proper. -/
private theorem affineSpan_insert_points_ne_top (p : EuclideanSpace ℝ (Fin d))
    (j : Fin M.numCells) {S : Finset (Fin (d + 1))} (hSlt : S.card < d) :
    affineSpan ℝ (insert p ((M.cell j).points '' (S : Set (Fin (d + 1))))) ≠ ⊤ := by
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · intro htop
    have hsing :
        insert p ((M.cell j).points '' ((∅ : Finset (Fin (d + 1))) : Set (Fin (d + 1)))) =
        ({p} : Set (EuclideanSpace ℝ (Fin d))) := by simp
    rw [hsing] at htop
    have h0 : Module.finrank ℝ (affineSpan ℝ ({p} : Set (EuclideanSpace ℝ (Fin d)))).direction =
        Module.finrank ℝ (⊤ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))).direction := by
      simpa using congrArg (fun A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)) =>
        Module.finrank ℝ A.direction) htop
    rw [direction_affineSpan, vectorSpan_singleton, finrank_bot,
      AffineSubspace.direction_top, finrank_top, finrank_euclideanSpace_fin] at h0
    exact NeZero.ne d h0.symm
  · have hSpos : 0 < S.card := hSne.card_pos
    let T : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)) :=
      affineSpan ℝ ((M.cell j).points '' (S : Set (Fin (d + 1))))
    have hfin : Module.finrank ℝ T.direction + 1 <
        Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
      have hle := finrank_vectorSpan_image_finset_le ℝ (M.cell j).points S
        (n := S.card - 1) (by omega)
      rw [Finset.coe_image] at hle
      rw [direction_affineSpan, finrank_euclideanSpace_fin]
      omega
    simpa only [T, affineSpan_insert_affineSpan] using
      T.affineSpan_insert_ne_top_of_finrank hfin p

/-- Inside `ball x r₀`, find an interior cell point `q` whose ray to an exterior point `p`
avoids every proper affine subspace spanned by `p` and fewer than `d` vertices of any cell. -/
private theorem exists_interior_point_avoiding_codim2 {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ frontier M.domain) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ (i₀ : Fin M.numCells) (q p : EuclideanSpace ℝ (Fin d)),
      q ∈ ball x r₀ ∧ q ∈ (M.cell i₀).interior ∧ p ∈ ball x r₀ ∧ p ∉ M.domain ∧
      ∀ (j : Fin M.numCells) (S : Finset (Fin (d + 1))), S.card < d →
        q ∉ affineSpan ℝ (insert p ((M.cell j).points '' (S : Set (Fin (d + 1))))) := by
  obtain ⟨i₀, hi₀⟩ := M.mem_domain.1 (M.isClosed_domain.closure_subset hx.1)
  have hp_ex : ∃ p ∈ ball x r₀, p ∉ M.domain := by
    by_contra h
    push Not at h
    exact hx.2 (mem_interior.2 ⟨ball x r₀, h, isOpen_ball, mem_ball_self hr₀⟩)
  obtain ⟨p, hp_ball, hp_not⟩ := hp_ex
  let V : Set (EuclideanSpace ℝ (Fin d)) := ball x r₀ ∩ (M.cell i₀).interior
  have hV_open : IsOpen V := isOpen_ball.inter
    ((M.cell i₀).interior_closedInterior (cellSpan (M.cell i₀)) ▸ isOpen_interior)
  have hV_ne : V.Nonempty := by
    have hcl := M.closure_interior_closedInterior_cell i₀
    rw [(M.cell i₀).interior_closedInterior (cellSpan (M.cell i₀))] at hcl
    obtain ⟨q₀, hq₀_int, hq₀_dist⟩ := Metric.mem_closure_iff.1 (hcl ▸ hi₀) r₀ hr₀
    exact ⟨q₀, by simpa [V, mem_ball, dist_comm] using hq₀_dist, hq₀_int⟩
  let A : {idx : Fin M.numCells × Finset (Fin (d + 1)) // idx.2.card < d} →
      AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)) := fun idx =>
    affineSpan ℝ (insert p ((M.cell idx.val.1).points '' (idx.val.2 : Set (Fin (d + 1)))))
  have hA : ∀ idx, A idx ≠ ⊤ := fun idx =>
    affineSpan_insert_points_ne_top M p idx.val.1 idx.property
  obtain ⟨q, ⟨hq_ball, hq_int⟩, hq_not⟩ :=
    AffineSubspace.exists_mem_open_genericLocus A hA hV_open hV_ne
  exact ⟨i₀, q, p, hq_ball, hq_int, hp_ball, hp_not, fun j S hS => hq_not ⟨(j, S), hS⟩⟩

omit [NeZero d] in
/-- Along the segment from an interior cell point `q ∈ B(x, r₀)` to an exterior point
`p ∈ B(x, r₀)`, the last time inside `M.domain` gives a point `y = lineMap q p t ∈ M.domain` in
`B(x, r₀)` with `t < 1` and `y ∉ interior M.domain`. -/
private theorem ray_exit_mem_and_not_mem_interior {i₀ : Fin M.numCells}
    {x q p : EuclideanSpace ℝ (Fin d)} {r₀ : ℝ}
    (hq_ball : q ∈ ball x r₀) (hq_int : q ∈ (M.cell i₀).interior)
    (hp_ball : p ∈ ball x r₀) (hp_not : p ∉ M.domain) :
    ∃ t < (1 : ℝ),
      AffineMap.lineMap q p t ∈ ball x r₀ ∧
      AffineMap.lineMap q p t ∈ M.domain ∧
      AffineMap.lineMap q p t ∉ interior M.domain := by
  let γ := Path.segment q p
  have hne : (range γ ∩ M.domain).Nonempty :=
    ⟨q, ⟨0, by simp [γ]⟩, M.closedInterior_subset_domain i₀
      ((M.cell i₀).interior_subset_closedInterior hq_int)⟩
  obtain ⟨t, ht_dom, ht_last⟩ := γ.exists_last_mem_of_isClosed M.isClosed_domain hne
  have ht_lt1 : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2 fun h1 => by
    have hpt : γ t = p := by simp [γ, h1]
    exact hp_not (hpt ▸ ht_dom)
  have hy_ball : γ t ∈ ball x r₀ := (convex_ball x r₀).lineMap_mem hq_ball hp_ball t.property
  have hy_not_int : γ t ∉ interior M.domain := fun hy_int => by
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (isOpen_interior.mem_nhds hy_int)
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1
      ((isOpen_ball.preimage γ.continuous).mem_nhds (mem_ball_self hδ))
    let t' : unitInterval :=
      ⟨min ((t : ℝ) + ε / 2) 1, le_min (by linarith [t.property.1]) zero_le_one,
        min_le_right _ _⟩
    have ht'_gt : t < t' := Subtype.coe_lt_coe.1 (lt_min (by linarith) ht_lt1)
    have ht'_ball : dist t' t < ε := by
      rw [Subtype.dist_eq, Real.dist_eq,
        abs_of_nonneg (sub_nonneg.2 (Subtype.coe_le_coe.2 ht'_gt.le))]
      linarith [min_le_left ((t : ℝ) + ε / 2) 1]
    exact ht_last t' ht'_gt (interior_subset (hball (hsub ht'_ball)))
  exact ⟨t, ht_lt1, hy_ball, ht_dom, hy_not_int⟩

/-- If `y = lineMap q p t` (`t < 1`) lies in `M.domain \ interior M.domain` and `q` avoids the
codimension-2 subspaces spanned by `p` and cell faces, then `y` is an open-facet point of some
cell. -/
private theorem ray_exit_has_exact_facet_support {q p : EuclideanSpace ℝ (Fin d)}
    {t : ℝ} (ht_lt1 : t < 1) (hy_dom : AffineMap.lineMap q p t ∈ M.domain)
    (hy_not_int : AffineMap.lineMap q p t ∉ interior M.domain)
    (hq_not : ∀ (j : Fin M.numCells) (S : Finset (Fin (d + 1))), S.card < d →
      q ∉ affineSpan ℝ (insert p ((M.cell j).points '' (S : Set (Fin (d + 1)))))) :
    ∃ (i : Fin M.numCells) (r : Fin (d + 1)),
      (cellBasis (M.cell i)).coord r (AffineMap.lineMap q p t) = 0 ∧
      ∀ s ≠ r, 0 < (cellBasis (M.cell i)).coord s (AffineMap.lineMap q p t) := by
  let y := AffineMap.lineMap q p t
  obtain ⟨i, hyi⟩ := M.mem_domain.1 hy_dom
  let S : Finset (Fin (d + 1)) := Finset.univ.filter fun s => 0 < (cellBasis (M.cell i)).coord s y
  have hcoord_zero : ∀ s ∉ S, (cellBasis (M.cell i)).coord s y = 0 := fun s hs =>
    le_antisymm
      (not_lt.1 fun hp => hs (Finset.mem_filter.2 ⟨Finset.mem_univ s, hp⟩))
      (((M.cell i).mem_closedInterior_iff_forall_coord_nonneg (cellSpan _)).1 hyi s)
  have hS_ne_top : S.card ≠ d + 1 := fun hcard => by
    have hS_univ : S = Finset.univ := Finset.eq_univ_of_card S (by simp [hcard])
    have hy_int : y ∈ (M.cell i).interior :=
      ((M.cell i).mem_interior_iff_forall_coord_pos _).2 fun s => by
        have hs_mem : s ∈ S := by rw [hS_univ]; exact Finset.mem_univ s
        exact (Finset.mem_filter.1 hs_mem).2
    exact hy_not_int (M.coe_domainOpens ▸ M.interior_cell_subset_domainOpens i hy_int)
  have hS_ge_d : d ≤ S.card := by
    by_contra hlt
    push Not at hlt
    let T : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)) :=
      affineSpan ℝ ((M.cell i).points '' (S : Set (Fin (d + 1))))
    have hyT : y ∈ T := by
      have hy_span : y ∈ affineSpan ℝ ((cellBasis (M.cell i)) '' (S : Set (Fin (d + 1)))) := by
        rw [AffineBasis.mem_affineSpan_image_iff]
        exact hcoord_zero
      simpa only [T, Simplex.coe_affineBasis] using hy_span
    have hq_not_mem : q ∉ affineSpan ℝ (insert p (T : Set (EuclideanSpace ℝ (Fin d)))) := by
      simpa only [T, affineSpan_insert_affineSpan] using hq_not i S hlt
    have hnot := T.lineMap_not_mem_of_not_mem_affineSpan_insert_of_ne_zero hq_not_mem
      (sub_ne_zero.2 ht_lt1.ne')
    rw [AffineMap.lineMap_apply_one_sub] at hnot
    exact hnot hyT
  have hS_card : S.card = d := by
    have := Finset.card_le_univ S; simp only [Fintype.card_fin] at this; omega
  obtain ⟨r, hr⟩ := Finset.card_eq_one.1
    (by rw [Finset.card_compl, Fintype.card_fin, hS_card, add_tsub_cancel_left] : Sᶜ.card = 1)
  refine ⟨i, r, ?_, fun s hs => ?_⟩
  · exact hcoord_zero r (by rw [← Finset.mem_compl, hr]; exact Finset.mem_singleton_self r)
  · have hs_mem : s ∈ S := by rw [← Finset.notMem_compl, hr, Finset.mem_singleton]; exact hs
    exact (Finset.mem_filter.1 hs_mem).2

/-- Every point of `frontier M.domain` lies in some closed boundary facet of `M`. -/
theorem exists_isBoundaryFacet_mem {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ frontier M.domain) :
    ∃ i r, M.IsBoundaryFacet i r ∧ x ∈ ((M.cell i).faceOpposite r).closedInterior := by
  classical
  let S : Finset (Fin M.numCells × Fin (d + 1)) :=
    Finset.univ.filter fun p => x ∉ ((M.cell p.1).faceOpposite p.2).closedInterior
  have hopen : IsOpen (⋂ p ∈ S, (((M.cell p.1).faceOpposite p.2).closedInterior)ᶜ) :=
    isOpen_biInter_finset fun p _ =>
      ((M.cell p.1).faceOpposite p.2).isClosed_closedInterior.isOpen_compl
  have hxmem : x ∈ ⋂ p ∈ S, (((M.cell p.1).faceOpposite p.2).closedInterior)ᶜ :=
    mem_iInter₂.2 fun p hp => (Finset.mem_filter.1 hp).2
  obtain ⟨r₀, hr₀, hsub⟩ := Metric.mem_nhds_iff.1 (hopen.mem_nhds hxmem)
  obtain ⟨i₁, q, p, hq_ball, hq_int, hp_ball, hp_not, hq_not⟩ :=
    exists_interior_point_avoiding_codim2 M hx hr₀
  obtain ⟨t, ht_lt1, hy_ball, hy_dom, hy_not_int⟩ :=
    ray_exit_mem_and_not_mem_interior M hq_ball hq_int hp_ball hp_not
  obtain ⟨i, r, hyr, hypos⟩ :=
    ray_exit_has_exact_facet_support M ht_lt1 hy_dom hy_not_int hq_not
  have hbf : M.IsBoundaryFacet i r := by
    by_contra hnot
    exact hy_not_int (mem_interior_domain_of_not_isBoundaryFacet M hnot hyr hypos)
  refine ⟨i, r, hbf, ?_⟩
  by_contra hnot
  have hy_mem : AffineMap.lineMap q p t ∈ ((M.cell i).faceOpposite r).closedInterior :=
    ((M.cell i).mem_closedInterior_faceOpposite_iff _ r).2 ⟨hyr, fun s hs => (hypos s hs).le⟩
  exact mem_iInter₂.1 (hsub hy_ball) (i, r) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hnot⟩) hy_mem

/-- The frontier of the mesh domain is the union of its closed boundary facets. -/
theorem frontier_domain_eq_biUnion_isBoundaryFacet :
    frontier M.domain =
      ⋃ (i : Fin M.numCells) (r : Fin (d + 1)) (_ : M.IsBoundaryFacet i r),
        ((M.cell i).faceOpposite r).closedInterior := by
  ext x
  simp only [mem_iUnion, exists_prop]
  refine ⟨fun hx => M.exists_isBoundaryFacet_mem hx, fun ⟨i, r, hbf, hx⟩ => ?_⟩
  exact (M.closedInterior_faceOpposite_subset_frontier_iff i r).2 hbf hx

end BoundaryFacet

end TauCeti.SimplicialMesh
