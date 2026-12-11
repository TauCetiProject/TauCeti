/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Convex.PolyhedralCochain.Coboundary
public import TauCeti.Geometry.Convex.PolyhedralCochain.Stokes.Facet
public import TauCeti.Geometry.Convex.PolyhedralComplex.Skeleton
import TauCeti.LinearAlgebra.AffineSpace.Simplex.Basic

/-!
# Local Stokes for wall presentations near a joint

At a relative interior point of a joint, a sufficiently small complementary triangle whose
vertices avoid every supported wall has edges transverse to all those walls. Summing the wall
intersections on its oriented edges computes the joint's signed facet incidences.
The radius is uniform over the presentation. Wall coefficients may lie in an arbitrary
module, and the formula retains repeated contributions from walls with unbounded or
nonpointed supports as well.

Globally, the coboundary of a finite presentation supported on the walls of a complex splits over
the joints of the complex (`PolyhedralCochain.coboundary_ofFinsupp_eq_sum_joints`): each joint
contributes, on a chosen oriented cell, the signed incidence sum of the walls bounding it,
measured on a pair of vectors positively oriented for that cell.

Adapted from `Mei/Geometry/Convex/PolyhedralCochain/Stokes/Joint.lean` and
`Mei/Geometry/Convex/PolyhedralCochain/Meridian.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei),
commit `b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
Original copyright: Mei contributors.
-/

public section

open Set Module Filter Topology

namespace TauCeti

variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {h : Toric.IsIntegralLattice i}

namespace OrientedCell

/-- For a sufficiently small complementary triangle containing a relative interior point of the
joint in its interior, vertex avoidance makes its edges transverse to the wall cell, and the sum
of facet indices equals the signed sum of edge indices. -/
theorem exists_ball_isTransverse_and_sum_boundaryFacets_eq_sum_succAbove_at_joint
    (σ : OrientedCell h 1) (C : FinitePolyhedralComplex h)
    (hσ : σ.carrier ∈ C.cells) {J : Set V} (hJ : J ∈ C.joints)
    {p : V} (hp : p ∈ intrinsicInterior ℝ J) :
    ∃ ε > 0, ∀ s : Affine.Triangle ℝ V, p ∈ s.interior →
      IsCompl (affineSpan ℝ J).direction (vectorSpan ℝ (range s.points)) →
      convexHull ℝ (range s.points) ⊆ Metric.ball p ε →
      (∀ j, s.points j ∉ σ.carrier) →
      (∀ m : Fin 3, σ.IsTransverse (s.points ∘ m.succAbove)) ∧
      (∑ τ ∈ σ.boundaryFacets, τ.intersectionIndex s.points) =
        ∑ m : Fin 3, (-1 : ℤ) ^ (m : ℕ) * σ.intersectionIndex (s.points ∘ m.succAbove) := by
  by_cases hpσ : p ∈ σ.carrier
  · have hJC := (FinitePolyhedralComplex.mem_cellsOfCodimension.mp hJ).1
    have hJσ := C.subset_of_mem_intrinsicInterior hJC hσ hp hpσ
    have hface := (C.isPolyhedralFace_of_subset hJC hσ hJσ).isExposed
    have hdJ := (FinitePolyhedralComplex.mem_cellsOfCodimension.mp hJ).2
    rw [direction_affineSpan] at hdJ
    have hdim := σ.finrank_vectorSpan_add
    exact σ.exists_ball_isTransverse_and_sum_boundaryFacets_eq_sum_succAbove_of_facet
      hface (by omega) hp
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp σ.rational.isClosed.isOpen_compl p hpσ
    refine ⟨ε, hε, fun s _ _ hs _ => ?_⟩
    have hd : Disjoint (convexHull ℝ (range s.points)) σ.carrier :=
      Set.disjoint_left.mpr fun y hy hyσ => hball (hs hy) hyσ
    exact ⟨fun _ => σ.isTransverse_of_disjoint
      (hd.mono_left (convexHull_mono (range_comp_subset_range _ _))),
      σ.sum_intersectionIndex_boundaryFacets_eq_sum_succAbove_of_disjoint hd⟩

end OrientedCell

namespace PolyhedralCochain

variable {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]

/-- For a sufficiently small complementary triangle at a joint whose vertices avoid every
supported wall, all three edges are transverse to every supported wall. The boundary pairing
on the triangle equals the signed sum of pairings on the edges. -/
theorem exists_ball_isTransverse_and_intersectionPairing_coboundaryPresentation_eq_sum_succAbove
    (C : FinitePolyhedralComplex h) (f : OrientedCell h 1 →₀ E)
    (hf : ∀ σ ∈ f.support, σ.carrier ∈ C.cells)
    {J : Set V} (hJ : J ∈ C.joints) {p : V} (hp : p ∈ intrinsicInterior ℝ J) :
    ∃ ε > 0, ∀ s : Affine.Triangle ℝ V, p ∈ s.interior →
      IsCompl (affineSpan ℝ J).direction (vectorSpan ℝ (range s.points)) →
      convexHull ℝ (range s.points) ⊆ Metric.ball p ε →
      (∀ σ ∈ f.support, ∀ j, s.points j ∉ σ.carrier) →
      (∀ σ ∈ f.support, ∀ m : Fin 3, σ.IsTransverse (s.points ∘ m.succAbove)) ∧
      OrientedCell.intersectionPairing (R := R) s.points (coboundaryPresentation (R := R) f) =
        ∑ m : Fin 3, (-1 : ℤ) ^ (m : ℕ) •
          OrientedCell.intersectionPairing (R := R) (s.points ∘ m.succAbove) f := by
  classical
  choose r hr hlocal using fun σ : f.support =>
    σ.val.exists_ball_isTransverse_and_sum_boundaryFacets_eq_sum_succAbove_at_joint
      C (hf σ σ.property) hJ hp
  have hnear : ∀ᶠ y in 𝓝 p, ∀ σ : f.support, y ∈ Metric.ball p (r σ) :=
    eventually_all.mpr fun σ => Metric.ball_mem_nhds p (hr σ)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hnear
  refine ⟨ε, hε, fun s hps hT hs hv => ?_⟩
  have hstokes (σ : OrientedCell h 1) (hσ : σ ∈ f.support) :=
    hlocal ⟨σ, hσ⟩ s hps hT (fun y hy => hball (hs hy) ⟨σ, hσ⟩) (hv σ hσ)
  refine ⟨fun σ hσ => (hstokes σ hσ).1, ?_⟩
  rw [intersectionPairing_coboundaryPresentation]
  simp only [OrientedCell.intersectionPairing_apply, Finsupp.sum, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  rw [← Finset.sum_smul, (hstokes σ hσ).2, Finset.sum_smul]
  simp only [mul_smul]

/-- A sufficiently small complementary triangle containing `p` in its interior computes
the joint incidence of a finite wall presentation by the signed edge sum when its vertices
avoid every wall in the presentation support. The edges are transverse to every supported wall,
and the triangle is transverse to the entire boundary presentation. -/
theorem exists_ball_isTransverse_and_sum_incident_eq_sum_succAbove
    (C : FinitePolyhedralComplex h) (f : OrientedCell h 1 →₀ E)
    (hf : ∀ σ ∈ f.support, σ.carrier ∈ C.cells)
    {J : Set V} (hJ : J ∈ C.joints) {p : V} (hp : p ∈ intrinsicInterior ℝ J) :
    ∃ ε > 0, ∀ s : Affine.Triangle ℝ V, p ∈ s.interior →
      IsCompl (affineSpan ℝ J).direction (vectorSpan ℝ (range s.points)) →
      convexHull ℝ (range s.points) ⊆ Metric.ball p ε →
      (∀ σ ∈ f.support, ∀ j, s.points j ∉ σ.carrier) →
      (∀ τ ∈ (coboundaryPresentation (R := R) f).support, τ.IsTransverse s.points) ∧
      (∀ σ ∈ f.support, ∀ m : Fin 3, σ.IsTransverse (s.points ∘ m.succAbove)) ∧
      (∑ σ ∈ f.support, ∑ τ ∈ σ.boundaryFacets with τ.carrier = J,
        (τ.orientation.evalSign (fun j : Fin 2 => s.points j.succ - s.points 0) : ℤ) • f σ) =
        ∑ m : Fin 3, (-1 : ℤ) ^ (m : ℕ) •
          OrientedCell.intersectionPairing (R := R) (s.points ∘ m.succAbove) f := by
  classical
  obtain ⟨ε, hε, hstokes⟩ :=
    exists_ball_isTransverse_and_intersectionPairing_coboundaryPresentation_eq_sum_succAbove
      (R := R) C f hf hJ hp
  obtain ⟨r, hr, _, hfront, hother, _⟩ := C.exists_ball_inter_support_codimensionGE_eq hJ hp
  refine ⟨min ε r, lt_min hε hr, fun s hps hT hs hv => ?_⟩
  have hsr := hs.trans (Metric.ball_subset_ball (min_le_right ε r))
  have ho : ∀ Q ∈ C.joints, Q ≠ J → Disjoint (convexHull ℝ (range s.points)) Q :=
    fun Q hQ hn =>
      (hother Q (C.cellsOfCodimension_subset_cells_codimensionGE 2 hQ) hn).mono_left hsr
  have hphull : p ∈ convexHull ℝ (range s.points) := by
    rw [s.convexHull_eq_closedInterior]
    exact s.interior_subset_closedInterior hps
  obtain ⟨hedges, hpair⟩ :=
    hstokes s hps hT (hs.trans (Metric.ball_subset_ball (min_le_left ε r))) hv
  refine ⟨fun τ hτ => ?_, hedges, ?_⟩
  · obtain ⟨σ, hσ, hτ'⟩ := exists_mem_boundaryFacets_of_mem_support_coboundaryPresentation f hτ
    rcases eq_or_ne τ.carrier J with he | hn
    · refine τ.isTransverse_of_isCompl (he ▸ hT) (he ▸ hfront.mono_left hsr) fun j => ?_
      have hdir : Disjoint (affineSpan ℝ (range s.points)).direction
          (affineSpan ℝ J).direction := by
        rw [direction_affineSpan]
        exact hT.disjoint.symm
      have huniq := (affineSpan ℝ (range s.points)).subsingleton_inter_of_disjoint_direction
        (affineSpan ℝ J) hdir
      refine Set.disjoint_left.mpr fun x hx hxτ => ?_
      have heq : x = p := huniq
        ⟨convexHull_subset_affineSpan _ (convexHull_mono (range_comp_subset_range _ _) hx),
          subset_affineSpan ℝ _ (he ▸ hxτ)⟩
        ⟨convexHull_subset_affineSpan _ hphull, subset_affineSpan ℝ _ (intrinsicInterior_subset hp)⟩
      exact Set.disjoint_left.mp (s.disjoint_interior_closedInterior_faceOpposite j) hps
        (heq ▸ s.convexHull_range_comp_succAbove j ▸ hx)
    · exact τ.isTransverse_of_disjoint
        (ho _ (σ.mem_cellsOfCodimension_of_mem_boundaryFacets C (hf σ hσ) hτ') hn)
  · rw [← intersectionPairing_coboundaryPresentation_eq_sum_incident (R := R) C f hf
      ⟨p, hphull, intrinsicInterior_subset hp⟩ ho]
    exact hpair

/-- Combining all signed boundary facets of a codimension-one presentation that share a
joint carrier collects their signed coefficients, measured on a pair of vectors positively
oriented for a chosen oriented cell of that joint, on that cell. -/
theorem sum_mk_boundaryFacets_carrier_eq (f : OrientedCell h 1 →₀ E) {J : Set V}
    (τ₀ : OrientedCell h 2) (hτ₀ : τ₀.carrier = J) {v : Fin 2 → V}
    (hpos : 0 < τ₀.orientation.someVector v) :
    (∑ σ ∈ f.support, ∑ τ ∈ σ.boundaryFacets with τ.carrier = J,
        PolyhedralCochain.mk (R := R) τ (f σ)) =
      PolyhedralCochain.mk (R := R) τ₀
        (∑ σ ∈ f.support, ∑ τ ∈ σ.boundaryFacets with τ.carrier = J,
          (τ.orientation.evalSign v : ℤ) • f σ) := by
  simp only [map_sum, map_zsmul]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ hτ => ?_
  have hτJ : τ.carrier = J := (Finset.mem_filter.mp hτ).2
  rcases τ.eq_or_eq_reverse_of_carrier_eq τ₀ (hτJ.trans hτ₀.symm) with rfl | rfl
  · have hs : τ.orientation.evalSign v = 1 := by
      rw [Module.Ray.evalSign_eq_sign_someVector, sign_pos hpos]
    simp [hs]
  · have hs : τ₀.reverse.orientation.evalSign v = -1 := by
      rw [OrientedCell.reverse_orientation, Module.Ray.evalSign_neg,
        Module.Ray.evalSign_eq_sign_someVector, sign_pos hpos]
    rw [hs, PolyhedralCochain.mk_reverse]
    simp

/-- The coboundary of a finite presentation supported on complex walls decomposes over the
joints of the complex, with each joint coefficient given by the signed incidence sum measured
on a pair of vectors positively oriented for the chosen oriented cell of that joint. -/
theorem coboundary_ofFinsupp_eq_sum_joints (C : FinitePolyhedralComplex h)
    (f : OrientedCell h 1 →₀ E) (hf : ∀ σ ∈ f.support, σ.carrier ∈ C.walls)
    (σ : C.joints → OrientedCell h 2) (hσ : ∀ j, (σ j).carrier = (j : Set V))
    (v : C.joints → Fin 2 → V) (hpos : ∀ j, 0 < (σ j).orientation.someVector (v j)) :
    letI := Fintype.ofFinite C.joints
    coboundary (ofFinsupp (R := R) f) =
      ∑ j : C.joints, PolyhedralCochain.mk (R := R) (σ j)
        (∑ σ_wall ∈ f.support, ∑ τ ∈ σ_wall.boundaryFacets with τ.carrier = (j : Set V),
          (τ.orientation.evalSign (v j) : ℤ) • f σ_wall) := by
  classical
  let := Fintype.ofFinite C.joints
  have hsplit (σ_wall : OrientedCell h 1) (hσw : σ_wall ∈ f.support) :
      (∑ τ ∈ σ_wall.boundaryFacets, PolyhedralCochain.mk (R := R) τ (f σ_wall)) =
        ∑ j : C.joints, ∑ τ ∈ σ_wall.boundaryFacets with τ.carrier = (j : Set V),
          PolyhedralCochain.mk (R := R) τ (f σ_wall) := by
    have hsum (j : C.joints) :
        (∑ τ ∈ σ_wall.boundaryFacets with τ.carrier = (j : Set V),
            PolyhedralCochain.mk (R := R) τ (f σ_wall)) =
          ∑ τ ∈ σ_wall.boundaryFacets.attach,
            if τ.val.carrier = (j : Set V) then PolyhedralCochain.mk (R := R) τ.val (f σ_wall)
            else 0 := by
      rw [Finset.sum_filter, ← Finset.sum_attach σ_wall.boundaryFacets
        (f := fun τ => if τ.carrier = (j : Set V) then
          PolyhedralCochain.mk (R := R) τ (f σ_wall) else 0)]
    simp_rw [hsum]
    rw [Finset.sum_comm, ← Finset.sum_attach σ_wall.boundaryFacets
      (f := fun τ => PolyhedralCochain.mk (R := R) τ (f σ_wall))]
    refine Finset.sum_congr rfl fun τ _ => ?_
    let j₀ : C.joints :=
      ⟨τ.val.carrier, σ_wall.mem_cellsOfCodimension_of_mem_boundaryFacets C
        (FinitePolyhedralComplex.mem_cellsOfCodimension.mp (hf σ_wall hσw)).1 τ.property⟩
    have hite : (∑ j : C.joints, if τ.val.carrier = (j : Set V) then
          PolyhedralCochain.mk (R := R) τ.val (f σ_wall) else 0) =
        ∑ j : C.joints, if j₀ = j then
          PolyhedralCochain.mk (R := R) τ.val (f σ_wall) else 0 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [j₀, Subtype.ext_iff]
    rw [hite, Finset.sum_ite_eq Finset.univ j₀]
    simp
  calc
    coboundary (ofFinsupp (R := R) f)
      = ∑ σ_wall ∈ f.support, ∑ τ ∈ σ_wall.boundaryFacets,
          PolyhedralCochain.mk (R := R) τ (f σ_wall) := by
        rw [coboundary_ofFinsupp, coboundaryPresentation_apply, map_sum]
        simp_rw [map_sum, ofFinsupp_single]
    _ = ∑ σ_wall ∈ f.support, ∑ j : C.joints,
          ∑ τ ∈ σ_wall.boundaryFacets with τ.carrier = (j : Set V),
            PolyhedralCochain.mk (R := R) τ (f σ_wall) :=
        Finset.sum_congr rfl fun σ_wall hσw => hsplit σ_wall hσw
    _ = ∑ j : C.joints, ∑ σ_wall ∈ f.support,
          ∑ τ ∈ σ_wall.boundaryFacets with τ.carrier = (j : Set V),
            PolyhedralCochain.mk (R := R) τ (f σ_wall) := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun j _ =>
          sum_mk_boundaryFacets_carrier_eq f (σ j) (hσ j) (hpos j)

end PolyhedralCochain

end TauCeti
