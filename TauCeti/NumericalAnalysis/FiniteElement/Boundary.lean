/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.W1p.Zero
public import TauCeti.NumericalAnalysis.FiniteElement.Mesh
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.LinearAlgebra.AffineSpace.Simplex.Centroid
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Normed.Affine.Simplex
import TauCeti.Analysis.Sobolev.Trace.FlatBoundary
import TauCeti.LinearAlgebra.AffineSpace.Basis
import TauCeti.LinearAlgebra.AffineSpace.Simplex.AffineBasis

/-!
# Boundary facets and boundary vanishing on simplicial meshes

For a conforming simplicial mesh `M` in positive dimension `d`, a **boundary facet** of `M` is a
facet `K.faceOpposite r` of a cell `K = M.cell i` whose vertices are not all vertices of any
other cell of `M` (`TauCeti.SimplicialMesh.IsBoundaryFacet`). By conformity and disjointness of
open cells:

* a point of an open facet (barycentric coordinate `r` equal to `0` and all others positive) lies in
  `interior M.domain` when the facet is shared with another cell, and lies on `frontier M.domain`
  with an explicit flat-boundary ball neighbourhood when it is a boundary facet;
* consequently a facet is a boundary facet if and only if its closed simplex is contained in
  `frontier M.domain` (`TauCeti.SimplicialMesh.closedInterior_faceOpposite_subset_frontier_iff`),
  and `frontier M.domain` is the union of the closed boundary facets
  (`TauCeti.SimplicialMesh.frontier_domain_eq_biUnion_isBoundaryFacet`).

Combining the flat-boundary balls on open boundary facets with
`TauCeti.W1p.eq_zero_of_mem_w1p0Submodule_of_inner_lt` and density of open facets yields the
boundary-vanishing converse for zero-boundary Sobolev functions: any function `f` continuous on
`M.domain` that agrees almost everywhere on `M.domainOpens` with an element of
`W^{1,p}_0(M.domainOpens)` (`1 ≤ p ≤ ∞`) vanishes everywhere on `frontier M.domain`
(`TauCeti.SimplicialMesh.eq_zero_of_mem_frontier_of_mem_w1p0Submodule`).

## References

* A. Ern and J.-L. Guermond, *Finite Elements I: Approximation and Interpolation*, Springer,
  2021, Definition 8.11 and Theorem 18.8.
* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Springer, 2008, Section 3.3.
-/

public section

noncomputable section

namespace TauCeti.SimplicialMesh

open Affine Metric MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal InnerProductSpace Topology

section Barycentric

variable {d : ℕ}

/-- The affine basis formed by the vertices of a `d`-simplex in `EuclideanSpace ℝ (Fin d)`. -/
private abbrev cellBasis (K : Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    AffineBasis (Fin (d + 1)) ℝ (EuclideanSpace ℝ (Fin d)) :=
  K.affineBasis (K.affineSpan_eq_top finrank_euclideanSpace_fin)

private theorem mem_closedInterior_iff_forall_coord_nonneg
    {K : Simplex ℝ (EuclideanSpace ℝ (Fin d)) d} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ K.closedInterior ↔ ∀ s, 0 ≤ (cellBasis K).coord s x := by
  have hx := (cellBasis K).affineCombination_coord_eq_self x
  have hsum := (cellBasis K).sum_coord_apply_eq_one x
  have hcoe : ⇑(cellBasis K) = K.points := K.coe_affineBasis _
  conv_lhs => rw [← hx, hcoe]
  rw [K.affineCombination_mem_closedInterior_iff hsum]
  refine ⟨fun h s => (h s).1, fun h s => ⟨h s, ?_⟩⟩
  exact (Finset.single_le_sum (fun t _ => h t) (Finset.mem_univ s)).trans_eq hsum

private theorem mem_interior_iff_forall_coord_pos [NeZero d]
    {K : Simplex ℝ (EuclideanSpace ℝ (Fin d)) d} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ K.interior ↔ ∀ s, 0 < (cellBasis K).coord s x := by
  have hx := (cellBasis K).affineCombination_coord_eq_self x
  have hsum := (cellBasis K).sum_coord_apply_eq_one x
  have hcoe : ⇑(cellBasis K) = K.points := K.coe_affineBasis _
  conv_lhs => rw [← hx, hcoe]
  rw [K.affineCombination_mem_interior_iff hsum]
  refine ⟨fun h s => (h s).1, fun h s => ⟨h s, ?_⟩⟩
  have : Nontrivial (Fin (d + 1)) := Fin.nontrivial_iff_two_le.2 (by have := NeZero.pos d; omega)
  obtain ⟨t, hts⟩ := exists_ne s
  have hle : (cellBasis K).coord s x + (cellBasis K).coord t x ≤ 1 := by
    rw [← hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
    exact add_le_add le_rfl
      (Finset.single_le_sum (fun u _ => (h u).le) (Finset.mem_erase.2 ⟨hts, Finset.mem_univ t⟩))
  linarith [h t]

private theorem mem_closedInterior_faceOpposite_iff [NeZero d]
    {K : Simplex ℝ (EuclideanSpace ℝ (Fin d)) d} {r : Fin (d + 1)}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ (K.faceOpposite r).closedInterior ↔
      (cellBasis K).coord r x = 0 ∧ ∀ s ≠ r, 0 ≤ (cellBasis K).coord s x := by
  have hx := (cellBasis K).affineCombination_coord_eq_self x
  have hsum := (cellBasis K).sum_coord_apply_eq_one x
  have hcoe : ⇑(cellBasis K) = K.points := K.coe_affineBasis _
  conv_lhs => rw [← hx, hcoe, Simplex.faceOpposite]
  rw [K.affineCombination_mem_closedInterior_face_iff_mem_Icc _ hsum]
  refine ⟨fun ⟨h1, h2⟩ => ⟨h2 r (by simp), fun s hs => (h1 s (by simp [hs])).1⟩, ?_⟩
  rintro ⟨hr, hs⟩
  refine ⟨fun s hs' => ⟨hs s (by simpa using hs'), ?_⟩, fun s hs' => ?_⟩
  · have hnonneg : ∀ t, 0 ≤ (cellBasis K).coord t x := fun t =>
      if ht : t = r then ht ▸ hr.ge else hs t ht
    exact (Finset.single_le_sum (fun t _ => hnonneg t) (Finset.mem_univ s)).trans_eq hsum
  · obtain rfl : s = r := by simpa using hs'
    exact hr

private theorem coord_faceOppositeCentroid_eq [NeZero d]
    (K : Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (r s : Fin (d + 1)) :
    (cellBasis K).coord s (K.faceOppositeCentroid r) = if s = r then 0 else (d : ℝ)⁻¹ := by
  rw [K.faceOppositeCentroid_eq_affineCombination, ← K.coe_affineBasis (K.affineSpan_eq_top
    finrank_euclideanSpace_fin)]
  have hsum : ∑ _ ∈ ({r}ᶜ : Finset (Fin (d + 1))), (d : ℝ)⁻¹ = 1 := by
    simp [Finset.card_compl, NeZero.ne d]
  by_cases hs : s = r
  · subst hs
    simp only [↓reduceIte]
    exact (cellBasis K).coord_apply_combination_of_notMem (by simp) hsum
  · simp only [hs, ↓reduceIte]
    exact (cellBasis K).coord_apply_combination_of_mem (by simp [hs]) hsum

/-- A small ball around a point with positive coordinates away from `r` keeps those coordinates
positive. -/
private theorem exists_ball_coord_pos (K : Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (r : Fin (d + 1)) {y : EuclideanSpace ℝ (Fin d)} (hy : ∀ s ≠ r, 0 < (cellBasis K).coord s y) :
    ∃ δ > 0, ∀ z ∈ ball y δ, ∀ s ≠ r, 0 < (cellBasis K).coord s z := by
  have hcont (s : Fin (d + 1)) : Continuous ((cellBasis K).coord s) :=
    continuous_barycentric_coord (cellBasis K) s
  have hnhds : ∀ s ∈ ({r}ᶜ : Finset (Fin (d + 1))),
      {z | 0 < (cellBasis K).coord s z} ∈ 𝓝 y := fun s hs =>
    (isOpen_lt continuous_const (hcont s)).mem_nhds (hy s (by simpa using hs))
  have hall : (⋂ s ∈ ({r}ᶜ : Finset (Fin (d + 1))), {z | 0 < (cellBasis K).coord s z}) ∈ 𝓝 y :=
    (Filter.biInter_finset_mem {r}ᶜ).2 hnhds
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hall
  exact ⟨δ, hδ, fun z hz s hs => by simpa using mem_iInter₂.1 (hball hz) s (by simp [hs])⟩

/-- Moving from any closed-facet point slightly toward the facet centroid yields open-facet points
converging to the original point. -/
private theorem tendsto_openFacet_seq [NeZero d] (K : Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    {r : Fin (d + 1)} {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ (K.faceOpposite r).closedInterior) :
    ∃ y : ℕ → EuclideanSpace ℝ (Fin d),
      (∀ n, y n ∈ (K.faceOpposite r).closedInterior) ∧
      (∀ n, (cellBasis K).coord r (y n) = 0) ∧
      (∀ n s, s ≠ r → 0 < (cellBasis K).coord s (y n)) ∧
      Tendsto y atTop (𝓝 x) := by
  let y : ℕ → EuclideanSpace ℝ (Fin d) :=
    fun n => AffineMap.lineMap x (K.faceOppositeCentroid r) ((1 : ℝ) / (n + 2))
  obtain ⟨hxr, hx_nonneg⟩ := mem_closedInterior_faceOpposite_iff.1 hx
  have hyr (n : ℕ) : (cellBasis K).coord r (y n) = 0 := by
    rw [((cellBasis K).coord r).apply_lineMap, hxr, coord_faceOppositeCentroid_eq]
    simp
  have hypos (n : ℕ) (s : Fin (d + 1)) (hs : s ≠ r) : 0 < (cellBasis K).coord s (y n) := by
    rw [((cellBasis K).coord s).apply_lineMap, coord_faceOppositeCentroid_eq]
    simp only [hs, ↓reduceIte, AffineMap.lineMap_apply_ring']
    have ht0 : (0 : ℝ) < 1 / (n + 2 : ℝ) := by positivity
    have ht1 : (0 : ℝ) < 1 - 1 / (n + 2 : ℝ) := by
      have : (1 : ℝ) / (n + 2 : ℝ) < 1 := (div_lt_one (by positivity)).2 (by linarith)
      linarith
    have hd : (0 : ℝ) < (d : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 (NeZero.pos d))
    nlinarith [hx_nonneg s hs]
  have hy_mem (n : ℕ) : y n ∈ (K.faceOpposite r).closedInterior :=
    mem_closedInterior_faceOpposite_iff.2 ⟨hyr n, fun s hs => (hypos n s hs).le⟩
  have htend : Tendsto y atTop (𝓝 x) := by
    have hcont : Continuous fun t : ℝ => AffineMap.lineMap x (K.faceOppositeCentroid r) t := by
      fun_prop
    have h0 : AffineMap.lineMap x (K.faceOppositeCentroid r) (0 : ℝ) = x := by simp
    have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 2)) atTop (𝓝 0) := by
      refine (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
        fun n => ?_
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
      ring
    exact h0 ▸ (hcont.tendsto 0).comp hinv
  exact ⟨y, hy_mem, hyr, hypos, htend⟩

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
    apply h j hij
    rw [Simplex.range_faceOpposite_points]
    rintro - ⟨s, hs, rfl⟩
    have hmem : (M.cell i).points s ∈ (M.cell i).closedInterior ∩ (M.cell j).closedInterior :=
      ⟨(M.cell i).point_mem_closedInterior s,
        hsub ((M.cell i).point_mem_closedInterior_faceOpposite_iff.2 hs)⟩
    rw [M.conforming i j] at hmem
    have hspan := convexHull_subset_affineSpan _ hmem
    have hsub' : range (M.cell i).points ∩ range (M.cell j).points =
        (cellBasis (M.cell i)) '' {t | (M.cell i).points t ∈ range (M.cell j).points} := by
      ext p
      simp only [mem_inter_iff, mem_range, mem_image, mem_ofPred_eq, Simplex.coe_affineBasis]
      exact ⟨fun ⟨⟨t, ht⟩, hp⟩ => ⟨t, ht ▸ hp, ht⟩, fun ⟨t, ht, hp⟩ => ⟨⟨t, hp⟩, hp ▸ ht⟩⟩
    rw [hsub', SetLike.mem_coe, AffineBasis.mem_affineSpan_image_iff] at hspan
    by_contra hnot
    have hc := hspan s hnot
    have h1 : (cellBasis (M.cell i)).coord s ((M.cell i).points s) = 1 := by
      rw [← (M.cell i).coe_affineBasis ((M.cell i).affineSpan_eq_top finrank_euclideanSpace_fin)]
      simpa using (cellBasis (M.cell i)).coord_apply s s
    linarith
  · intro h j hij hsub
    apply h j hij
    rw [← ((M.cell i).faceOpposite r).convexHull_eq_closedInterior,
      ← (M.cell j).convexHull_eq_closedInterior]
    exact convexHull_mono hsub

/-- Find the opposite vertex `r'` of cell `j` when all vertices of `(M.cell i).faceOpposite r`
belong to cell `j`. -/
private theorem exists_opposite_vertex_of_subset_range {i j : Fin M.numCells} {r : Fin (d + 1)}
    (hsub : range ((M.cell i).faceOpposite r).points ⊆ range (M.cell j).points) :
    ∃ r' : Fin (d + 1),
      (M.cell j).points '' {r'}ᶜ = range ((M.cell i).faceOpposite r).points := by
  classical
  have hmap : ∀ s ∈ ({r}ᶜ : Finset (Fin (d + 1))),
      ∃ t : Fin (d + 1), (M.cell j).points t = (M.cell i).points s := fun s hs =>
    hsub (by rw [Simplex.range_faceOpposite_points]; exact ⟨s, by simpa using hs, rfl⟩)
  choose f hf using hmap
  let T : Finset (Fin (d + 1)) :=
    ({r}ᶜ : Finset (Fin (d + 1))).attach.image fun s => f s.val s.property
  have hT_sub : ∀ t ∈ T, (M.cell j).points t ∈ range ((M.cell i).faceOpposite r).points := by
    intro t ht
    rw [Finset.mem_image] at ht
    obtain ⟨⟨s, hs⟩, -, rfl⟩ := ht
    rw [hf s hs, Simplex.range_faceOpposite_points]
    exact ⟨s, by simpa using hs, rfl⟩
  have hT_inj : Set.InjOn (fun s : {x // x ∈ ({r}ᶜ : Finset (Fin (d + 1)))} => f s.val s.property)
      Set.univ := by
    intro ⟨s₁, hs₁⟩ _ ⟨s₂, hs₂⟩ _ heq
    have := (hf s₁ hs₁).symm.trans (congrArg (M.cell j).points heq |>.trans (hf s₂ hs₂))
    exact Subtype.ext ((M.cell i).independent.injective this)
  have hT_card : T.card = d := by
    rw [Finset.card_image_of_injOn (hT_inj.mono (Set.subset_univ _)), Finset.card_attach,
      Finset.card_compl, Fintype.card_fin, Finset.card_singleton, add_tsub_cancel_right]
  have hTc_card : Tᶜ.card = 1 := by
    rw [Finset.card_compl, Fintype.card_fin, hT_card, add_tsub_cancel_left]
  obtain ⟨r', hr'⟩ := Finset.card_eq_one.1 hTc_card
  have hT_eq : T = {r'}ᶜ := by rw [← compl_compl T, hr']
  refine ⟨r', Set.eq_of_subset_of_ncard_le ?_ ?_ ((Set.finite_range _).subset Subset.rfl)⟩
  · rintro - ⟨t, ht, rfl⟩
    exact hT_sub t (hT_eq ▸ by simpa using ht)
  · rw [Simplex.range_faceOpposite_points,
      Set.ncard_image_of_injective _ (M.cell i).independent.injective,
      Set.ncard_image_of_injective _ (M.cell j).independent.injective]
    simp

/-- When cell `j` shares facet `r` of cell `i`, the `r`-th barycentric coordinate of `cell i` is a
scalar multiple of the `r'`-th barycentric coordinate of `cell j`. -/
private theorem coord_eq_mul_coord_of_faceOpposite_eq {i j : Fin M.numCells} {r r' : Fin (d + 1)}
    (heq : (M.cell j).points '' {r'}ᶜ = range ((M.cell i).faceOpposite r).points)
    (z : EuclideanSpace ℝ (Fin d)) :
    (cellBasis (M.cell i)).coord r z =
      (cellBasis (M.cell i)).coord r ((M.cell j).points r') *
        (cellBasis (M.cell j)).coord r' z := by
  let bj := cellBasis (M.cell j)
  let bi := cellBasis (M.cell i)
  have hsum := bj.sum_coord_apply_eq_one z
  have h1 := congrArg (bi.coord r) (bj.affineCombination_coord_eq_self z)
  rw [Finset.univ.map_affineCombination (⇑bj) _ hsum (bi.coord r),
    Finset.affineCombination_eq_linear_combination _ _ _ hsum] at h1
  simp only [Function.comp_apply, smul_eq_mul] at h1
  have hzero : ∀ t ∈ Finset.univ, t ≠ r' → bj.coord t z * bi.coord r (bj t) = 0 := by
    intro t _ ht
    have hcoe_j : bj t = (M.cell j).points t := congrFun ((M.cell j).coe_affineBasis
      ((M.cell j).affineSpan_eq_top finrank_euclideanSpace_fin)) t
    have hmem : bj t ∈ range ((M.cell i).faceOpposite r).points :=
      hcoe_j ▸ heq ▸ ⟨t, ht, rfl⟩
    rw [Simplex.range_faceOpposite_points, ← (M.cell i).coe_affineBasis
      ((M.cell i).affineSpan_eq_top finrank_euclideanSpace_fin)] at hmem
    have hspan : bj t ∈ affineSpan ℝ ((cellBasis (M.cell i)) '' {r}ᶜ) :=
      subset_affineSpan ℝ _ hmem
    rw [AffineBasis.mem_affineSpan_image_iff] at hspan
    simp [bi, hspan r (by simp)]
  rw [← h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ r')]
  have hrest : ∑ t ∈ Finset.univ.erase r', bj.coord t z * bi.coord r (bj t) = 0 :=
    Finset.sum_eq_zero fun t ht => hzero t (Finset.mem_univ t) (Finset.ne_of_mem_erase ht)
  rw [hrest, add_zero, mul_comm, ← congrFun ((M.cell j).coe_affineBasis
    ((M.cell j).affineSpan_eq_top finrank_euclideanSpace_fin)) r']

omit [NeZero d] in
/-- On a shared facet between cells `i` and `j`, the opposite coordinate vanishes at an open-facet
point `y` and the scalar transition factor `coord r (bj r')` is nonzero. -/
private theorem sharedFacet_opposite_coord_eq_zero {i j : Fin M.numCells} {r r' : Fin (d + 1)}
    {y : EuclideanSpace ℝ (Fin d)}
    (hrel : ∀ z, (cellBasis (M.cell i)).coord r z =
      (cellBasis (M.cell i)).coord r ((M.cell j).points r') *
        (cellBasis (M.cell j)).coord r' z)
    (hyr : (cellBasis (M.cell i)).coord r y = 0) :
    (cellBasis (M.cell j)).coord r' y = 0 ∧
      (cellBasis (M.cell i)).coord r ((M.cell j).points r') ≠ 0 := by
  have hc_ne : (cellBasis (M.cell i)).coord r ((M.cell j).points r') ≠ 0 := by
    intro h0
    have h1 : (cellBasis (M.cell i)).coord r ((M.cell i).points r) = 0 := by
      rw [hrel _, h0, zero_mul]
    have h2 : (cellBasis (M.cell i)).coord r ((M.cell i).points r) = 1 := by
      rw [← (M.cell i).coe_affineBasis ((M.cell i).affineSpan_eq_top finrank_euclideanSpace_fin)]
      simpa using (cellBasis (M.cell i)).coord_apply r r
    linarith
  have hyj_r' : (cellBasis (M.cell j)).coord r' y = 0 := by
    have h := hrel y
    rw [hyr] at h
    exact (mul_eq_zero.1 h.symm).resolve_left hc_ne
  exact ⟨hyj_r', hc_ne⟩

/-- For an open-facet point `y` of cell `i` on a facet shared with `j ≠ i`, the barycentric
coordinates of `cell j` are zero at `r'` and positive away from `r'`. -/
private theorem sharedFacet_coord_pos {i j : Fin M.numCells} {r r' : Fin (d + 1)}
    {y : EuclideanSpace ℝ (Fin d)}
    (heq : (M.cell j).points '' {r'}ᶜ = range ((M.cell i).faceOpposite r).points)
    (hrel : ∀ z, (cellBasis (M.cell i)).coord r z =
      (cellBasis (M.cell i)).coord r ((M.cell j).points r') *
        (cellBasis (M.cell j)).coord r' z)
    (hyr : (cellBasis (M.cell i)).coord r y = 0)
    (hypos : ∀ s ≠ r, 0 < (cellBasis (M.cell i)).coord s y) :
    (∀ t ≠ r', 0 < (cellBasis (M.cell j)).coord t y) ∧
      (cellBasis (M.cell j)).coord r' y = 0 ∧
      (cellBasis (M.cell i)).coord r ((M.cell j).points r') ≠ 0 := by
  obtain ⟨hyj_r', hc_ne⟩ := sharedFacet_opposite_coord_eq_zero M hrel hyr
  have hsub_closed : ((M.cell i).faceOpposite r).closedInterior ⊆ (M.cell j).closedInterior := by
    rw [← ((M.cell i).faceOpposite r).convexHull_eq_closedInterior,
      ← (M.cell j).convexHull_eq_closedInterior]
    exact convexHull_mono (heq ▸ image_subset_range _ _)
  have hyj_nonneg : ∀ t, 0 ≤ (cellBasis (M.cell j)).coord t y :=
    mem_closedInterior_iff_forall_coord_nonneg.1 <| hsub_closed <|
      mem_closedInterior_faceOpposite_iff.2 ⟨hyr, fun s hs => (hypos s hs).le⟩
  refine ⟨fun t ht => lt_of_le_of_ne (hyj_nonneg t) fun h0 => ?_, hyj_r', hc_ne⟩
  have hmem_span : y ∈ affineSpan ℝ ((cellBasis (M.cell j)) '' {t, r'}ᶜ) := by
    rw [AffineBasis.mem_affineSpan_image_iff]
    intro u hu
    rw [mem_compl_iff, not_not, mem_insert_iff, mem_singleton_iff] at hu
    rcases hu with rfl | rfl <;> [exact h0.symm; exact hyj_r']
  have hpt_t : (M.cell j).points t ∈ (M.cell i).points '' {r}ᶜ := by
    rw [← Simplex.range_faceOpposite_points, ← heq]; exact ⟨t, ht, rfl⟩
  obtain ⟨s₀, hs₀r, hs₀⟩ := hpt_t
  have hsub_tr : (cellBasis (M.cell j)) '' {t, r'}ᶜ ⊆ (cellBasis (M.cell i)) '' {r, s₀}ᶜ := by
    rintro - ⟨u, hu, rfl⟩
    have hut : u ≠ t := fun h => hu (by simp [h])
    have hur' : u ≠ r' := fun h => hu (by simp [h])
    have hpt_u : (M.cell j).points u ∈ (M.cell i).points '' {r}ᶜ := by
      rw [← Simplex.range_faceOpposite_points, ← heq]; exact ⟨u, hur', rfl⟩
    obtain ⟨s, hsr, hs⟩ := hpt_u
    have hss₀ : s ≠ s₀ := fun h => hut <| (M.cell j).independent.injective <| by
      rw [← hs, h, hs₀]
    refine ⟨s, ?_, by simpa [Simplex.coe_affineBasis] using hs⟩
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
    exact ⟨by simpa using hsr, hss₀⟩
  have hyi_span := affineSpan_mono ℝ hsub_tr hmem_span
  rw [AffineBasis.mem_affineSpan_image_iff] at hyi_span
  exact (hypos s₀ (by simpa using hs₀r)).ne' (hyi_span s₀ (by simp))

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
  obtain ⟨δ, hδ, hball⟩ := exists_ball_coord_pos (M.cell i) r hypos
  have hcont : Continuous fun t : ℝ => AffineMap.lineMap y ((M.cell j).points r') t := by fun_prop
  have h1 : {t : ℝ | AffineMap.lineMap y ((M.cell j).points r') t ∈ ball y δ} ∈ 𝓝[>] 0 :=
    nhdsWithin_le_nhds ((isOpen_ball.preimage hcont).mem_nhds (by simp [hδ]))
  have h2 : {t : ℝ | t < 1} ∈ 𝓝[>] (0 : ℝ) := nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  obtain ⟨t, ⟨ht_ball, ht_lt1⟩, ht0⟩ :=
    Filter.nonempty_of_mem (Filter.inter_mem (Filter.inter_mem h1 h2) self_mem_nhdsWithin)
  have ht0' : 0 < t := ht0
  have ht_lt1' : t < 1 := ht_lt1
  let z := AffineMap.lineMap y ((M.cell j).points r') t
  have hzi : z ∈ (M.cell i).interior := mem_interior_iff_forall_coord_pos.2 fun s => by
    by_cases hsr : s = r
    · subst hsr
      rw [((cellBasis (M.cell i)).coord s).apply_lineMap, hyr, AffineMap.lineMap_apply_ring']
      nlinarith
    · exact hball z ht_ball s hsr
  have hzj : z ∈ (M.cell j).interior := mem_interior_iff_forall_coord_pos.2 fun u => by
    rw [((cellBasis (M.cell j)).coord u).apply_lineMap]
    by_cases hur' : u = r'
    · subst hur'
      have h1u : (cellBasis (M.cell j)).coord u ((M.cell j).points u) = 1 := by
        rw [← (M.cell j).coe_affineBasis ((M.cell j).affineSpan_eq_top finrank_euclideanSpace_fin)]
        simpa using (cellBasis (M.cell j)).coord_apply u u
      rw [hyj_r', h1u, AffineMap.lineMap_apply_ring']
      linarith
    · have h0u : (cellBasis (M.cell j)).coord u ((M.cell j).points r') = 0 := by
        rw [← (M.cell j).coe_affineBasis ((M.cell j).affineSpan_eq_top finrank_euclideanSpace_fin)]
        simpa [hur'] using (cellBasis (M.cell j)).coord_apply u r'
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
  obtain ⟨r', heq⟩ := exists_opposite_vertex_of_subset_range M hsub
  have hrel := coord_eq_mul_coord_of_faceOpposite_eq M heq
  obtain ⟨hyj_pos, hyj_r', hc_ne⟩ := sharedFacet_coord_pos M heq hrel hyr hypos
  have hc_neg := sharedFacet_coord_opposite_neg M hij hyr hypos hyj_r' hyj_pos hc_ne
  obtain ⟨δ₁, hδ₁, hball₁⟩ := exists_ball_coord_pos (M.cell i) r hypos
  obtain ⟨δ₂, hδ₂, hball₂⟩ := exists_ball_coord_pos (M.cell j) r' hyj_pos
  refine mem_interior.2 ⟨ball y (min δ₁ δ₂), fun z hz => ?_, isOpen_ball,
    mem_ball_self (lt_min hδ₁ hδ₂)⟩
  have hz₁ : z ∈ ball y δ₁ := (ball_subset_ball (min_le_left _ _)) hz
  have hz₂ : z ∈ ball y δ₂ := (ball_subset_ball (min_le_right _ _)) hz
  rcases le_total 0 ((cellBasis (M.cell i)).coord r z) with hle | hge
  · refine M.closedInterior_subset_domain i
      (mem_closedInterior_iff_forall_coord_nonneg.2 fun s => ?_)
    exact if hs : s = r then hs ▸ hle else (hball₁ z hz₁ s hs).le
  · refine M.closedInterior_subset_domain j
      (mem_closedInterior_iff_forall_coord_nonneg.2 fun t => ?_)
    by_cases ht : t = r'
    · subst ht
      have hprod : (cellBasis (M.cell i)).coord r ((M.cell j).points t) *
          (cellBasis (M.cell j)).coord t z ≤ 0 := hrel z ▸ hge
      exact nonneg_of_mul_nonpos_right hprod hc_neg
    · exact (hball₂ z hz₂ t ht).le

omit [NeZero d] in
/-- Represent the `r`-th barycentric coordinate around a facet point `y` as `z ↦ ⟪ν, z - y⟫`. -/
private theorem exists_inward_normal_coord (K : Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    {r : Fin (d + 1)} {y : EuclideanSpace ℝ (Fin d)} (hyr : (cellBasis K).coord r y = 0) :
    ∃ ν : EuclideanSpace ℝ (Fin d), ν ≠ 0 ∧ ∀ z, (cellBasis K).coord r z = ⟪ν, z - y⟫_ℝ := by
  let bi := cellBasis K
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin d)) := (bi.coord r).linear.toContinuousLinearMap
  let ν : EuclideanSpace ℝ (Fin d) := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm L
  have hcoord_eq (z : EuclideanSpace ℝ (Fin d)) : bi.coord r z = ⟪ν, z - y⟫_ℝ := by
    have hL : ⟪ν, z - y⟫_ℝ = L (z - y) := InnerProductSpace.toDual_symm_apply
    have haff : (bi.coord r).linear (z - y) = bi.coord r z - bi.coord r y :=
      (bi.coord r).linear_apply_vsub z y
    rw [hyr, sub_zero] at haff
    rw [hL]
    exact haff.symm
  have hν : ν ≠ 0 := by
    intro h0
    have h1 := hcoord_eq (K.points r)
    rw [h0, inner_zero_left] at h1
    have hpt : bi r = K.points r :=
      congrFun (K.coe_affineBasis (K.affineSpan_eq_top finrank_euclideanSpace_fin)) r
    have h2 : bi.coord r (K.points r) = 1 := by
      rw [← hpt]
      simp [bi.coord_apply r r]
    linarith
  exact ⟨ν, hν, hcoord_eq⟩

/-- An open-facet point `y` on a boundary facet has a ball disjoint from all other closed cells. -/
private theorem exists_ball_disjoint_other_cells {i : Fin M.numCells} {r : Fin (d + 1)}
    (hbf : M.IsBoundaryFacet i r) {y : EuclideanSpace ℝ (Fin d)}
    (hyi : y ∈ (M.cell i).closedInterior) (hypos : ∀ s ≠ r, 0 < (cellBasis (M.cell i)).coord s y) :
    ∃ δ' > 0, ∀ j ≠ i, Disjoint (ball y δ') (M.cell j).closedInterior := by
  have hmiss (j : Fin M.numCells) :
      ∃ δj > 0, j ≠ i → Disjoint (ball y δj) (M.cell j).closedInterior := by
    by_cases hij : j = i
    · exact ⟨1, one_pos, fun h => (h hij).elim⟩
    · have hnot : y ∉ (M.cell j).closedInterior := fun hyj =>
        hbf j hij (subset_range_points_of_mem_closedInterior_of_coord_pos M hyi hyj hypos)
      obtain ⟨δj, hδj, hsub⟩ := Metric.mem_nhds_iff.1
        ((M.cell j).isClosed_closedInterior.isOpen_compl.mem_nhds hnot)
      exact ⟨δj, hδj, fun _ => Set.disjoint_left.2 fun z hz => hsub hz⟩
  choose δj hδj_pos hδj_disj using hmiss
  let δ' : ℝ := Finset.univ.inf' ⟨i, Finset.mem_univ i⟩ δj
  refine ⟨δ', (Finset.lt_inf'_iff ⟨i, Finset.mem_univ i⟩).2 fun j _ => hδj_pos j, fun j hji => ?_⟩
  exact (hδj_disj j hji).mono_left (ball_subset_ball (Finset.inf'_le _ (Finset.mem_univ j)))

/-- At an open-facet point `y` of a boundary facet, there exist a nonzero inward normal `ν` and a
radius `δ > 0` such that `B(y, δ) ∩ {⟪ν, z - y⟫ ≥ 0}` lies in the cell,
`B(y, δ) ∩ {⟪ν, z - y⟫ > 0}` lies in `M.domainOpens`, and `B(y, δ) ∩ {⟪ν, z - y⟫ < 0}` misses
`M.domain`. -/
private theorem exists_ball_flat_boundary_of_isBoundaryFacet {i : Fin M.numCells} {r : Fin (d + 1)}
    (hbf : M.IsBoundaryFacet i r) {y : EuclideanSpace ℝ (Fin d)}
    (hyr : (cellBasis (M.cell i)).coord r y = 0)
    (hypos : ∀ s ≠ r, 0 < (cellBasis (M.cell i)).coord s y) :
    ∃ (ν : EuclideanSpace ℝ (Fin d)) (δ : ℝ), ν ≠ 0 ∧ 0 < δ ∧
      (ball y δ ∩ {z | 0 ≤ ⟪ν, z - y⟫_ℝ} ⊆ (M.cell i).closedInterior) ∧
      (ball y δ ∩ {z | 0 < ⟪ν, z - y⟫_ℝ} ⊆
        (M.domainOpens : Set (EuclideanSpace ℝ (Fin d)))) ∧
      (ball y δ ∩ {z | ⟪ν, z - y⟫_ℝ < 0} ⊆ M.domainᶜ) := by
  obtain ⟨ν, hν, hcoord_eq⟩ := exists_inward_normal_coord (M.cell i) hyr
  have hyi : y ∈ (M.cell i).closedInterior :=
    mem_closedInterior_iff_forall_coord_nonneg.2 fun s => if hs : s = r then hs ▸ hyr.ge
      else (hypos s hs).le
  obtain ⟨δ₁, hδ₁, hdisj⟩ := exists_ball_disjoint_other_cells M hbf hyi hypos
  obtain ⟨δ₀, hδ₀, hball₀⟩ := exists_ball_coord_pos (M.cell i) r hypos
  refine ⟨ν, min δ₀ δ₁, hν, lt_min hδ₀ hδ₁, ?_, ?_, ?_⟩
  · rintro z ⟨hzB, hz0⟩
    refine mem_closedInterior_iff_forall_coord_nonneg.2 fun s => ?_
    exact if hs : s = r then hs ▸ (hcoord_eq z).symm ▸ hz0
      else (hball₀ z (ball_subset_ball (min_le_left _ _) hzB) s hs).le
  · rintro z ⟨hzB, hz0⟩
    refine M.interior_closedInterior_subset_domainOpens i ?_
    rw [(M.cell i).interior_closedInterior
      ((M.cell i).affineSpan_eq_top finrank_euclideanSpace_fin)]
    exact mem_interior_iff_forall_coord_pos.2 fun s =>
      if hs : s = r then hs ▸ (hcoord_eq z).symm ▸ hz0
      else hball₀ z (ball_subset_ball (min_le_left _ _) hzB) s hs
  · rintro z ⟨hzB, hz0⟩ hzD
    obtain ⟨j, hzj⟩ := M.mem_domain.1 hzD
    by_cases hji : j = i
    · subst hji
      have hnonneg := mem_closedInterior_iff_forall_coord_nonneg.1 hzj r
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
      mem_closedInterior_faceOpposite_iff.2 ⟨by simp [c, coord_faceOppositeCentroid_eq],
        fun s hs => by simp [c, coord_faceOppositeCentroid_eq, hs]⟩
    have hc_int : c ∈ interior M.domain :=
      mem_interior_domain_of_not_isBoundaryFacet M hnot
        (by simp [c, coord_faceOppositeCentroid_eq])
        fun s hs => by simp [c, coord_faceOppositeCentroid_eq, hs, Nat.cast_pos.2 (NeZero.pos d)]
    exact (hsub hc_mem).2 hc_int
  · intro hbf x hx
    obtain ⟨y, -, hyr, hypos, htend⟩ := tendsto_openFacet_seq (M.cell i) hx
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

private theorem finrank_direction_affineSpan_insert_lt (p : EuclideanSpace ℝ (Fin d))
    (K : Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) {S : Finset (Fin (d + 1))} (hS : S.card < d) :
    Module.finrank ℝ
        (affineSpan ℝ (insert p (K.points '' (S : Set (Fin (d + 1)))))).direction <
      Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
  rw [direction_affineSpan, finrank_euclideanSpace_fin]
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · have hsing : insert p (K.points '' ((∅ : Finset (Fin (d + 1))) : Set (Fin (d + 1)))) =
        ({p} : Set (EuclideanSpace ℝ (Fin d))) := by
      simp
    rw [hsing, vectorSpan_singleton, finrank_bot]
    exact NeZero.pos d
  · have hSpos : 0 < S.card := hSne.card_pos
    have h1 := finrank_vectorSpan_insert_le_set ℝ (K.points '' (S : Set (Fin (d + 1)))) p
    have h2 := finrank_vectorSpan_image_finset_le ℝ K.points S (n := S.card - 1) (by omega)
    rw [Finset.coe_image] at h2
    omega

/-- The union of proper affine subspaces spanned by `p` and fewer than `d` vertices of any cell has
zero Lebesgue volume. -/
private theorem volume_codim2_bad_eq_zero (p : EuclideanSpace ℝ (Fin d)) :
    volume (⋃ (j : Fin M.numCells)
      (S ∈ Finset.univ.filter fun S : Finset (Fin (d + 1)) => S.card < d),
      (affineSpan ℝ (insert p ((M.cell j).points '' (S : Set (Fin (d + 1))))) :
        Set (EuclideanSpace ℝ (Fin d)))) = 0 := by
  refine measure_iUnion_null fun j =>
    (measure_biUnion_null_iff (Finset.finite_toSet _).countable).2 fun S hS => ?_
  have hSlt : S.card < d := (Finset.mem_filter.1 hS).2
  have hne : affineSpan ℝ (insert p ((M.cell j).points '' (S : Set (Fin (d + 1))))) ≠ ⊤ := by
    intro htop
    have hlt := finrank_direction_affineSpan_insert_lt p (M.cell j) hSlt
    rw [htop, AffineSubspace.direction_top, finrank_top] at hlt
    exact hlt.false
  exact Measure.addHaar_affineSubspace volume _ hne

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
  let bad : Set (EuclideanSpace ℝ (Fin d)) := ⋃ (j : Fin M.numCells)
    (S ∈ Finset.univ.filter fun S : Finset (Fin (d + 1)) => S.card < d),
    (affineSpan ℝ (insert p ((M.cell j).points '' (S : Set (Fin (d + 1))))) :
      Set (EuclideanSpace ℝ (Fin d)))
  let V : Set (EuclideanSpace ℝ (Fin d)) := ball x r₀ ∩ (M.cell i₀).interior
  have hV_open : IsOpen V := isOpen_ball.inter
    ((M.cell i₀).interior_closedInterior ((M.cell i₀).affineSpan_eq_top finrank_euclideanSpace_fin)
      ▸ isOpen_interior)
  have hV_ne : V.Nonempty := by
    have hconv : Convex ℝ (M.cell i₀).closedInterior :=
      (M.cell i₀).convexHull_eq_closedInterior ▸ convex_convexHull ℝ _
    have hne_int : (interior (M.cell i₀).closedInterior).Nonempty :=
      hconv.interior_nonempty_iff_affineSpan_eq_top.2 <| by
        rw [← (M.cell i₀).convexHull_eq_closedInterior, affineSpan_convexHull]
        exact (M.cell i₀).affineSpan_eq_top finrank_euclideanSpace_fin
    have hcl := hconv.closure_interior_eq_closure_of_nonempty_interior hne_int
    rw [(M.cell i₀).isClosed_closedInterior.closure_eq, (M.cell i₀).interior_closedInterior
      ((M.cell i₀).affineSpan_eq_top finrank_euclideanSpace_fin)] at hcl
    obtain ⟨q₀, hq₀_int, hq₀_dist⟩ := Metric.mem_closure_iff.1 (hcl ▸ hi₀) r₀ hr₀
    exact ⟨q₀, by simpa [mem_ball, dist_comm] using hq₀_dist, hq₀_int⟩
  have hq_ex : ∃ q ∈ V, q ∉ bad := by
    by_contra h
    push Not at h
    exact (hV_open.measure_pos volume hV_ne).ne'
      (le_antisymm ((measure_mono h).trans (volume_codim2_bad_eq_zero M p).le) bot_le)
  obtain ⟨q, ⟨hq_ball, hq_int⟩, hq_not⟩ := hq_ex
  refine ⟨i₀, q, p, hq_ball, hq_int, hp_ball, hp_not, fun j S hS hqA => ?_⟩
  exact hq_not (mem_iUnion.2 ⟨j, mem_iUnion.2
    ⟨S, mem_iUnion.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ S, hS⟩, hqA⟩⟩⟩)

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
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t => AffineMap.lineMap q p t
  have hγ_cont : Continuous γ := by fun_prop
  let T : Set ℝ := Icc 0 1 ∩ γ ⁻¹' M.domain
  have hT_closed : IsClosed T := isClosed_Icc.inter (M.isClosed_domain.preimage hγ_cont)
  have hT_ne : T.Nonempty := ⟨0, left_mem_Icc.2 zero_le_one,
    M.closedInterior_subset_domain i₀
      ((M.cell i₀).interior_subset_closedInterior (by simpa [γ] using hq_int))⟩
  let t := sSup T
  have ht_mem : t ∈ T := hT_closed.csSup_mem hT_ne (bddAbove_Icc.mono inter_subset_left)
  have ht_lt1 : t < 1 := lt_of_le_of_ne ht_mem.1.2 fun h1 =>
    hp_not (by simpa [γ, h1] using ht_mem.2)
  let y := γ t
  have hy_ball : y ∈ ball x r₀ := (convex_ball x r₀).lineMap_mem hq_ball hp_ball ht_mem.1
  have hy_not_int : y ∉ interior M.domain := fun hy_int => by
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (isOpen_interior.mem_nhds hy_int)
    have h1 : {s : ℝ | γ s ∈ ball y δ} ∈ 𝓝 t :=
      (isOpen_ball.preimage hγ_cont).mem_nhds (by simp [y, hδ])
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 h1
    let t' := min (t + ε / 2) 1
    have ht'_gt : t < t' := lt_min (by linarith) ht_lt1
    have ht'_ball : dist t' t < ε := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]
      linarith [min_le_left (t + ε / 2) 1]
    have ht'_int : γ t' ∈ interior M.domain := hball (hsub ht'_ball)
    have ht'_mem : t' ∈ T :=
      ⟨⟨ht_mem.1.1.trans ht'_gt.le, min_le_right _ _⟩, interior_subset (s := M.domain) ht'_int⟩
    exact ht'_gt.not_ge (le_csSup (bddAbove_Icc.mono inter_subset_left) ht'_mem)
  exact ⟨t, ht_lt1, hy_ball, ht_mem.2, hy_not_int⟩

omit [NeZero d] in
private theorem lineMap_inv_eq_of_ne_one {q p : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (h1t : 1 - t ≠ 0) :
    AffineMap.lineMap p (AffineMap.lineMap q p t) (1 - t)⁻¹ = q := by
  apply smul_right_injective (EuclideanSpace ℝ (Fin d)) h1t
  simp only [AffineMap.lineMap_apply_module, smul_add, smul_smul]
  have hmul : (1 - t) * (1 - t)⁻¹ = 1 := mul_inv_cancel₀ h1t
  have hmul2 : (1 - t) * (1 - (1 - t)⁻¹) = -t := by rw [mul_sub, mul_one, hmul]; ring
  rw [hmul2, ← mul_assoc (1 - t) _ (1 - t), hmul, one_mul,
    ← mul_assoc (1 - t) (1 - t)⁻¹ t, hmul, one_mul]
  module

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
  have hS_ne_top : S.card ≠ d + 1 := fun hcard => by
    have hS_univ : S = Finset.univ := Finset.eq_univ_of_card S (by simp [hcard])
    have hy_int : y ∈ (M.cell i).interior := mem_interior_iff_forall_coord_pos.2 fun s => by
      have hs_mem : s ∈ S := by rw [hS_univ]; exact Finset.mem_univ s
      exact (Finset.mem_filter.1 hs_mem).2
    exact hy_not_int <| M.coe_domainOpens ▸ M.interior_closedInterior_subset_domainOpens i <| by
      rw [(M.cell i).interior_closedInterior
        ((M.cell i).affineSpan_eq_top finrank_euclideanSpace_fin)]
      exact hy_int
  have hS_ge_d : d ≤ S.card := by
    by_contra hlt
    push Not at hlt
    let A := affineSpan ℝ (insert p ((M.cell i).points '' (S : Set (Fin (d + 1)))))
    have hpA : p ∈ A := subset_affineSpan ℝ _ (mem_insert _ _)
    have hy_span : y ∈ affineSpan ℝ ((cellBasis (M.cell i)) '' (S : Set (Fin (d + 1)))) := by
      rw [AffineBasis.mem_affineSpan_image_iff]
      intro s hs
      have hle : ¬ 0 < (cellBasis (M.cell i)).coord s y := fun hp =>
        hs (Finset.mem_filter.2 ⟨Finset.mem_univ s, hp⟩)
      exact le_antisymm (not_lt.1 hle) (mem_closedInterior_iff_forall_coord_nonneg.1 hyi s)
    have hyA : y ∈ A := affineSpan_mono ℝ (by simp) hy_span
    have hqA := AffineMap.lineMap_mem (1 - t)⁻¹ hpA hyA
    exact hq_not i S hlt <| by
      rw [← lineMap_inv_eq_of_ne_one (q := q) (p := p) (sub_ne_zero.2 ht_lt1.ne')]
      exact hqA
  have hS_card : S.card = d := by
    have := Finset.card_le_univ S; simp only [Fintype.card_fin] at this; omega
  obtain ⟨r, hr⟩ := Finset.card_eq_one.1
    (by rw [Finset.card_compl, Fintype.card_fin, hS_card, add_tsub_cancel_left] : Sᶜ.card = 1)
  refine ⟨i, r, ?_, fun s hs => ?_⟩
  · have hr_not : r ∉ S := by rw [← Finset.mem_compl, hr]; exact Finset.mem_singleton_self r
    have hle : ¬ 0 < (cellBasis (M.cell i)).coord r y := fun hp =>
      hr_not (Finset.mem_filter.2 ⟨Finset.mem_univ _, hp⟩)
    exact le_antisymm (not_lt.1 hle) (mem_closedInterior_iff_forall_coord_nonneg.1 hyi r)
  · have hs_mem : s ∈ S := by rw [← Finset.notMem_compl, hr, Finset.mem_singleton]; exact hs
    exact (Finset.mem_filter.1 hs_mem).2

/-- Every point of `frontier M.domain` lies in some closed boundary facet of `M`. -/
theorem exists_isBoundaryFacet_mem {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ frontier M.domain) :
    ∃ i r, M.IsBoundaryFacet i r ∧ x ∈ ((M.cell i).faceOpposite r).closedInterior := by
  obtain ⟨i₀, _⟩ := M.mem_domain.1 (M.isClosed_domain.closure_subset hx.1)
  have : Nonempty (Fin M.numCells) := ⟨i₀⟩
  have hmiss (p : Fin M.numCells × Fin (d + 1)) :
      ∃ δ > 0, x ∉ ((M.cell p.1).faceOpposite p.2).closedInterior →
        Disjoint (ball x δ) ((M.cell p.1).faceOpposite p.2).closedInterior := by
    by_cases hmem : x ∈ ((M.cell p.1).faceOpposite p.2).closedInterior
    · exact ⟨1, one_pos, fun h => (h hmem).elim⟩
    · obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.1
        (((M.cell p.1).faceOpposite p.2).isClosed_closedInterior.isOpen_compl.mem_nhds hmem)
      exact ⟨δ, hδ, fun _ => Set.disjoint_left.2 fun z hz => hsub hz⟩
  choose δ hδ_pos hδ_disj using hmiss
  let r₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty δ
  have hr₀ : 0 < r₀ := (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun p _ => hδ_pos p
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
    mem_closedInterior_faceOpposite_iff.2 ⟨hyr, fun s hs => (hypos s hs).le⟩
  have hle : r₀ ≤ δ (i, r) := Finset.inf'_le _ (Finset.mem_univ (i, r))
  exact Set.disjoint_left.1 (hδ_disj (i, r) hnot) (ball_subset_ball hle hy_ball) hy_mem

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

section Converse

/-- **Boundary-vanishing converse on a simplicial mesh.** For any dimension `d`, any additive Haar
measure `mu`, and any `1 ≤ p ≤ ∞`, if `u ∈ W^{1,p}_0(M.domainOpens)` agrees almost everywhere on
`M.domainOpens` with a function `f` continuous on `M.domain`, then `f` vanishes at every point of
`frontier M.domain`. -/
theorem eq_zero_of_mem_frontier_of_mem_w1p0Submodule {d : ℕ} (M : SimplicialMesh d)
    {mu : Measure (EuclideanSpace ℝ (Fin d))} [mu.IsAddHaarMeasure]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {u : W1p mu M.domainOpens p}
    (hu0 : u ∈ w1p0Submodule mu M.domainOpens p) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContinuousOn f M.domain) (huf : W1p.value u =ᵐ[mu.restrict M.domainOpens] f)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ frontier M.domain) : f x = 0 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have : Subsingleton (EuclideanSpace ℝ (Fin 0)) := inferInstance
    exfalso
    rcases (M.domain : Set (EuclideanSpace ℝ (Fin 0))).eq_empty_or_nonempty with h0 | ⟨y, hy⟩
    · simp [h0] at hx
    · have huniv : M.domain = univ := Set.eq_univ_iff_forall.2 fun z => Subsingleton.elim z y ▸ hy
      simp [huniv] at hx
  · have : NeZero d := ⟨hd.ne'⟩
    obtain ⟨i, r, hbf, hx_facet⟩ := M.exists_isBoundaryFacet_mem hx
    obtain ⟨y, hy_mem, hyr, hypos, htend⟩ := tendsto_openFacet_seq (M.cell i) hx_facet
    have hy_zero (n : ℕ) : f (y n) = 0 := by
      obtain ⟨ν, δ, hν, hδ, hcell, hpos, hcompl⟩ :=
        exists_ball_flat_boundary_of_isBoundaryFacet M hbf (hyr n) (hypos n)
      refine W1p.eq_zero_of_mem_w1p0Submodule_of_inner_lt hu0 hν hδ
        (fun z hz => fun hzO => hcompl hz (interior_subset (M.coe_domainOpens ▸ hzO))) hpos
        (hf.mono (hcell.trans (M.closedInterior_subset_domain i))) huf
    have hcont_seq : Tendsto (fun n => f (y n)) atTop (𝓝 (f x)) := by
      refine (hf x (M.isClosed_domain.closure_subset hx.1)).tendsto.comp ?_
      refine tendsto_nhdsWithin_iff.2 ⟨htend, Eventually.of_forall fun n => ?_⟩
      exact M.closedInterior_subset_domain i
        ((M.cell i).closedInterior_faceOpposite_subset_closedInterior r (hy_mem n))
    exact tendsto_nhds_unique hcont_seq (by simp [hy_zero])

end Converse

end TauCeti.SimplicialMesh
