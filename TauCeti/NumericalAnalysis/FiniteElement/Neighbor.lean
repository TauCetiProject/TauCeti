/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.BoundaryFacet
public import TauCeti.Geometry.Euclidean.Altitude
import TauCeti.LinearAlgebra.AffineSpace.Simplex.Basic

/-!
# Neighbors across facets of a simplicial mesh

Each facet belongs to at most two cells. At the centroid of a shared facet the open cells
are locally disjoint open half-spaces, so their outward unit normals are opposite.
This determines the cell across the facet uniquely and lets one assemble jumps and normal
fluxes from the two traces. The optional index `TauCeti.SimplicialMesh.neighbor` is absent
precisely on boundary facets.
-/

public section

open Set Filter Topology
open scoped RealInnerProductSpace

namespace TauCeti.SimplicialMesh

variable {d : ℕ} [NeZero d] (M : SimplicialMesh d)
  {i j l : Fin M.numCells} {a b : Fin (d + 1)}

/-- The two outward normals at a shared facet are opposite. -/
theorem facetNormal_eq_neg_of_range_eq (hij : i ≠ j)
    (hab : range ((M.cell i).faceOpposite a).points =
      range ((M.cell j).faceOpposite b).points) :
    (M.cell i).facetNormal a = -(M.cell j).facetNormal b := by
  have hc : (M.cell i).faceOppositeCentroid a = (M.cell j).faceOppositeCentroid b :=
    Affine.Simplex.centroid_eq_of_range_eq hab
  have hKi := (M.cell i).affineSpan_eq_top finrank_euclideanSpace_fin
  have hKj := (M.cell j).affineSpan_eq_top finrank_euclideanSpace_fin
  have hi := (M.cell i).eventually_mem_interior_closedInterior_iff_faceOppositeCentroid hKi a
  have hj := (M.cell j).eventually_mem_interior_closedInterior_iff_faceOppositeCentroid hKj b
  rw [← hc] at hj
  let x := (M.cell i).faceOppositeCentroid a
  let u := (M.cell i).facetNormal a
  let v := (M.cell j).facetNormal b
  have hu : ‖u‖ = 1 := (M.cell i).norm_facetNormal a
  have hv : ‖v‖ = 1 := (M.cell j).norm_facetNormal b
  apply (inner_eq_neg_one_iff_of_norm_eq_one (𝕜 := ℝ) hu hv).mp
  symm
  refine (neg_one_le_real_inner_of_norm_eq_one hu hv).eq_or_lt.resolve_right fun h ↦ ?_
  -- Otherwise the direction -(u + v) enters both cells at once.
  have ht : Tendsto (fun t : ℝ ↦ x - t • (u + v)) (𝓝[>] 0) (𝓝 x) := by
    have ht : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (tendsto_const_nhds (x := x)).sub (ht.smul_const (u + v))
  obtain ⟨t, hmem, ht0⟩ := ((ht.eventually (hi.and hj)).and self_mem_nhdsWithin).exists
  have hneg : -t * (1 + ⟪u, v⟫) < 0 :=
    mul_neg_of_neg_of_pos (neg_neg_of_pos ht0) (by linarith)
  have hdis : Disjoint (M.cell i).interior (M.cell j).interior := M.disjoint_interior hij
  rw [← (M.cell i).interior_closedInterior hKi, ← (M.cell j).interior_closedInterior hKj] at hdis
  have hinner (p q : EuclideanSpace ℝ (Fin d)) (hp : ‖p‖ = 1) :
      ⟪x - t • (p + q) - x, p⟫ = -t * (1 + ⟪p, q⟫) := by
    rw [sub_sub_cancel_left, inner_neg_left, real_inner_smul_left, inner_add_left]
    simp [hp, real_inner_comm p q]
  refine disjoint_left.mp hdis (hmem.1.mpr ?_) (hmem.2.mpr ?_)
  · rwa [hinner u v hu]
  · rw [add_comm u v, hinner v u hv, real_inner_comm u]
    exact hneg

/-- At most one other cell can contain all the vertices of a given facet. -/
theorem eq_of_faceOpposite_subset (hji : j ≠ i) (hli : l ≠ i)
    (hj : range ((M.cell i).faceOpposite a).points ⊆ range (M.cell j).points)
    (hl : range ((M.cell i).faceOpposite a).points ⊆ range (M.cell l).points) : j = l := by
  obtain ⟨b, hb⟩ := (M.cell i).exists_range_faceOpposite_eq (M.cell j) a hj
  obtain ⟨c, hc⟩ := (M.cell i).exists_range_faceOpposite_eq (M.cell l) a hl
  by_contra hjl
  have he := M.facetNormal_eq_neg_of_range_eq hjl (hb.symm.trans hc)
  rw [M.facetNormal_eq_neg_of_range_eq hji hb.symm,
    M.facetNormal_eq_neg_of_range_eq hli hc.symm, neg_neg] at he
  have hz := congrArg (fun w ↦ ⟪w, (M.cell i).facetNormal a⟫) he
  norm_num [inner_neg_left, real_inner_self_eq_norm_sq] at hz

open Classical in
/-- The other cell incident to the facet of cell `i` opposite vertex `a`, if any. -/
noncomputable def neighbor (i : Fin M.numCells) (a : Fin (d + 1)) : Option (Fin M.numCells) :=
  if h : ∃ j, j ≠ i ∧ range ((M.cell i).faceOpposite a).points ⊆ range (M.cell j).points then
    some h.choose
  else none

@[simp]
theorem neighbor_eq_none_iff : M.neighbor i a = none ↔ M.IsBoundaryFacet i a := by
  rw [neighbor, isBoundaryFacet_iff]
  split
  next h => exact iff_of_false (by simp) fun hn ↦ hn _ h.choose_spec.1 h.choose_spec.2
  next h => exact iff_of_true rfl fun j hj hf ↦ h ⟨j, hj, hf⟩

theorem neighbor_eq_some_iff :
    M.neighbor i a = some j ↔
      j ≠ i ∧ range ((M.cell i).faceOpposite a).points ⊆ range (M.cell j).points := by
  rw [neighbor]
  split
  next h =>
    rw [Option.some.injEq]
    exact ⟨fun he ↦ he ▸ h.choose_spec, fun hj ↦
      M.eq_of_faceOpposite_subset h.choose_spec.1 hj.1 h.choose_spec.2 hj.2⟩
  next h => exact iff_of_false (by simp) fun hj ↦ h ⟨j, hj⟩

/-- Two cells share a facet exactly when one is the neighbor across a facet of the other. -/
theorem sharesFacet_iff_exists_neighbor_eq_some :
    M.SharesFacet i j ↔ ∃ a, M.neighbor i a = some j := by
  have hcard : M.SharesFacet i j ↔
      (range (M.cell i).points ∩ range (M.cell j).points).ncard = d := by
    classical
    rw [M.sharesFacet_iff_card_inter, ← ncard_coe_finset, Finset.coe_inter,
      M.coe_cellVertices, M.coe_cellVertices]
  constructor
  · intro h
    obtain ⟨a, ha⟩ := (M.cell i).exists_eq_range_faceOpposite_points_of_subset
      inter_subset_left (hcard.mp h)
    refine ⟨a, M.neighbor_eq_some_iff.mpr ⟨h.ne.symm, ?_⟩⟩
    rw [← ha]
    exact inter_subset_right
  · rintro ⟨a, ha⟩
    obtain ⟨hji, hsub⟩ := M.neighbor_eq_some_iff.mp ha
    apply hcard.mpr
    apply le_antisymm
    · by_contra! hlt
      -- Sharing all d + 1 vertices would put the common centroid in both interiors.
      have hc (k : Fin M.numCells) : (range (M.cell k).points).ncard = d + 1 := by
        rw [ncard_range_of_injective (M.cell k).independent.injective, Nat.card_fin]
      have hi := eq_of_subset_of_ncard_le inter_subset_left ((hc i).le.trans hlt)
      have hj := eq_of_subset_of_ncard_le inter_subset_right ((hc j).le.trans hlt)
      have he : (M.cell j).centroid = (M.cell i).centroid :=
        Affine.Simplex.centroid_eq_of_range_eq (hj.symm.trans hi)
      exact disjoint_left.mp (M.disjoint_interior hji) (M.cell j).centroid_mem_interior
        (he.symm ▸ (M.cell i).centroid_mem_interior)
    · have hi : range ((M.cell i).faceOpposite a).points ⊆ range (M.cell i).points := by
        rw [Affine.Simplex.range_faceOpposite_points]
        exact image_subset_range _ _
      simpa only [ncard_range_of_injective ((M.cell i).faceOpposite a).independent.injective,
        Nat.card_fin, Nat.sub_add_cancel NeZero.one_le] using ncard_le_ncard (subset_inter hi hsub)

/-- A neighbor is exactly a different cell containing the entire closed facet. -/
theorem neighbor_eq_some_iff_closedInterior_subset :
    M.neighbor i a = some j ↔ j ≠ i ∧
      ((M.cell i).faceOpposite a).closedInterior ⊆ (M.cell j).closedInterior := by
  classical
  let s := (finite_range ((M.cell i).faceOpposite a).points).toFinset
  have hs : (s : Set _) = range ((M.cell i).faceOpposite a).points := by simp [s]
  have hf : s ∈ M.toSimplicialComplex.faces := by
    rw [M.mem_toSimplicialComplex_faces, ← Finset.coe_nonempty, hs]
    refine ⟨range_nonempty _, i, ?_⟩
    rw [← Finset.coe_subset, hs, M.coe_cellVertices, Affine.Simplex.range_faceOpposite_points]
    exact image_subset_range _ _
  have hj : M.cellVertices j ∈ M.toSimplicialComplex.faces :=
    (M.mem_toSimplicialComplex_faces _).mpr
      ⟨Finset.card_pos.mp (by simp), j, Finset.Subset.refl _⟩
  have he := M.toSimplicialComplex.face_subset_face_iff hf hj
  rw [← Finset.coe_subset, hs, M.coe_cellVertices, Affine.Simplex.convexHull_eq_closedInterior,
    Affine.Simplex.convexHull_eq_closedInterior] at he
  rw [neighbor_eq_some_iff, he]

/-- A matching facet of the neighbor has the original cell as its neighbor. -/
theorem neighbor_eq_some_of_range_eq (hji : j ≠ i)
    (hab : range ((M.cell i).faceOpposite a).points =
      range ((M.cell j).faceOpposite b).points) :
    M.neighbor i a = some j := by
  refine M.neighbor_eq_some_iff.mpr ⟨hji, ?_⟩
  rw [hab, Affine.Simplex.range_faceOpposite_points]
  exact image_subset_range _ _

/-- Across an interior facet, the neighboring cell has a facet with the same vertices
whose neighbor is the original cell. -/
theorem neighbor_symm (h : M.neighbor i a = some j) :
    ∃ b, M.neighbor j b = some i ∧
      range ((M.cell i).faceOpposite a).points = range ((M.cell j).faceOpposite b).points := by
  obtain ⟨hji, hsub⟩ := M.neighbor_eq_some_iff.mp h
  obtain ⟨b, hb⟩ := (M.cell i).exists_range_faceOpposite_eq (M.cell j) a hsub
  exact ⟨b, M.neighbor_eq_some_of_range_eq hji.symm hb.symm, hb⟩

/-- Cancellation in a sum over oriented facets. The summands vanish on boundary facets
and the two orientations of each interior facet have opposite contributions. -/
theorem sum_eq_zero_of_neighbor {G : Type*} [AddCommMonoid G]
    (f : Fin M.numCells → Fin (d + 1) → G)
    (hboundary : ∀ i a, M.neighbor i a = none → f i a = 0)
    (hinterior : ∀ i a j b, M.neighbor i a = some j → M.neighbor j b = some i →
      ((M.cell i).faceOpposite a).closedInterior = ((M.cell j).faceOpposite b).closedInterior →
      (M.cell i).facetNormal a = -(M.cell j).facetNormal b → f i a + f j b = 0) :
    ∑ i, ∑ a, f i a = 0 := by
  let F := Fin M.numCells × Fin (d + 1)
  let R (p q : F) := M.neighbor p.1 p.2 = some q.1 ∧
    M.neighbor q.1 q.2 = some p.1 ∧
    range ((M.cell p.1).faceOpposite p.2).points = range ((M.cell q.1).faceOpposite q.2).points
  have unique {p q r : F} (hq : R p q) (hr : R p r) : q = r := by
    obtain ⟨j, b⟩ := q
    obtain ⟨l, c⟩ := r
    have hjl : j = l := Option.some.inj (hq.1.symm.trans hr.1)
    subst l
    have hbc : b = c := (M.cell j).range_faceOpposite_points_injective (hq.2.2.symm.trans hr.2.2)
    rw [hbc]
  have hex (p : F) : ∃ q, (M.neighbor p.1 p.2 = none ∧ q = p) ∨ R p q := by
    cases h : M.neighbor p.1 p.2 with
    | none => exact ⟨p, .inl ⟨rfl, rfl⟩⟩
    | some j =>
      obtain ⟨b, hb⟩ := M.neighbor_symm h
      exact ⟨(j, b), .inr ⟨h, hb⟩⟩
  choose g hg using hex
  rw [← Fintype.sum_prod_type']
  refine Finset.sum_ninvolution g (fun p ↦ ?_) (fun p hp ↦ ?_) (fun _ ↦ Finset.mem_univ _) ?_
  · rcases hg p with ⟨hn, he⟩ | h
    · simp [he, hboundary _ _ hn]
    · refine hinterior _ _ _ _ h.1 h.2.1 ?_
        (M.facetNormal_eq_neg_of_range_eq (M.neighbor_eq_some_iff.mp h.1).1.symm h.2.2)
      rw [← Affine.Simplex.convexHull_eq_closedInterior,
        ← Affine.Simplex.convexHull_eq_closedInterior, h.2.2]
  · rcases hg p with ⟨hn, -⟩ | h
    · exact (hp (hboundary _ _ hn)).elim
    · exact fun he ↦ (M.neighbor_eq_some_iff.mp h.1).1 (congrArg Prod.fst he)
  · intro p
    rcases hg p with ⟨-, he⟩ | h
    · rw [he, he]
    rcases hg (g p) with ⟨hn, -⟩ | h'
    · exact (Option.some_ne_none _ (h.2.1.symm.trans hn)).elim
    exact unique h' ⟨h.2.1, h.1, h.2.2.symm⟩

end TauCeti.SimplicialMesh
