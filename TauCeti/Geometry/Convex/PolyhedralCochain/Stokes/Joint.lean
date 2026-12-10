/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Convex.PolyhedralCochain.Stokes.Facet
public import TauCeti.Geometry.Convex.PolyhedralComplex.Skeleton

/-!
# Local Stokes for wall presentations near a joint

At a relative interior point of a joint, a sufficiently small complementary triangle
computes the joint's signed facet incidences by summing the wall intersections on
its oriented edges. The radius is uniform over the presentation. Wall coefficients
may lie in an arbitrary module, and the formula retains repeated contributions
and does not require bounded cells or pointed supports.

Adapted from `Mei/Geometry/Convex/PolyhedralCochain/Stokes/Joint.lean`,
`Mei/Geometry/Convex/PolyhedralCochain/Meridian.lean` and
`Mei/Geometry/Convex/PolyhedralCochain/Incidence.lean` in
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

/-- Near a point in the relative interior of a joint, the signed facet sum of a wall cell
pairs with a complementary triangle as the signed sum of the three edge pairings. -/
theorem exists_ball_sum_intersectionIndex_boundaryFacets_eq_sum_succAbove_at_joint
    (σ : OrientedCell h 1) (C : FinitePolyhedralComplex h)
    (hσ : σ.carrier ∈ C.cells) {J : Set V} (hJ : J ∈ C.joints)
    {p : V} (hp : p ∈ intrinsicInterior ℝ J) :
    ∃ ε > 0, ∀ s : Affine.Triangle ℝ V, p ∈ s.interior →
      IsCompl (affineSpan ℝ J).direction (vectorSpan ℝ (range s.points)) →
      convexHull ℝ (range s.points) ⊆ Metric.ball p ε →
      (∀ j, s.points j ∉ σ.carrier) →
      (∑ τ ∈ σ.boundaryFacets, τ.intersectionIndex s.points) =
        ∑ m : Fin 3, (-1 : ℤ) ^ (m : ℕ) * σ.intersectionIndex (s.points ∘ m.succAbove) := by
  by_cases hpσ : p ∈ σ.carrier
  · have hJC := (FinitePolyhedralComplex.mem_cellsOfCodimension.mp hJ).1
    have hJσ := C.subset_of_mem_intrinsicInterior hJC hσ hp hpσ
    have hface := (C.isPolyhedralFace_of_subset hJC hσ hJσ).isExposed
    have hdJ := (FinitePolyhedralComplex.mem_cellsOfCodimension.mp hJ).2
    rw [direction_affineSpan] at hdJ
    have hdim := σ.finrank_vectorSpan_add
    obtain ⟨ε, hε, hstokes⟩ :=
      σ.exists_ball_sum_intersectionIndex_boundaryFacets_eq_sum_succAbove_of_facet
        hface (by omega) hp
    obtain ⟨r, hr, _, _, hother, _⟩ := C.exists_ball_inter_support_codimensionGE_eq hJ hp
    refine ⟨min ε r, lt_min hε hr, fun s hps hT hs hv => ?_⟩
    refine hstokes s hps hT (hs.trans (Metric.ball_subset_ball (min_le_left _ _))) hv ?_
    intro τ hτ hn
    have hτC := σ.mem_cellsOfCodimension_of_mem_boundaryFacets C hσ hτ
    exact (hother _ (C.cellsOfCodimension_subset_cells_codimensionGE 2 hτC) hn).mono_left
      (hs.trans (Metric.ball_subset_ball (min_le_right _ _)))
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp σ.rational.isClosed.isOpen_compl p hpσ
    refine ⟨ε, hε, fun s _ _ hs _ => ?_⟩
    exact σ.sum_intersectionIndex_boundaryFacets_eq_sum_succAbove_of_disjoint
      (Set.disjoint_left.mpr fun y hy hyσ => hball (hs hy) hyσ)

end OrientedCell

namespace PolyhedralCochain

variable {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]

/-- Every cell occurring in the signed boundary presentation is a facet of a source cell
with nonzero coefficient. -/
theorem exists_mem_boundaryFacets_of_mem_support_coboundaryPresentation {k : ℕ}
    (f : OrientedCell h k →₀ E) {τ : OrientedCell h (k + 1)}
    (hτ : τ ∈ (coboundaryPresentation (R := R) f).support) :
    ∃ σ ∈ f.support, τ ∈ σ.boundaryFacets := by
  classical
  conv at hτ => rw [← Finsupp.sum_single f]
  simp only [Finsupp.sum, map_sum, coboundaryPresentation_single] at hτ
  obtain ⟨σ, hσ, hτ'⟩ := Finsupp.mem_support_finsetSum τ hτ
  obtain ⟨υ, hυ, hτυ⟩ := Finsupp.mem_support_finsetSum τ hτ'
  exact ⟨σ, hσ, Finset.mem_singleton.mp (Finsupp.support_single_subset hτυ) ▸ hυ⟩

/-- On a test meeting just one cell in the boundary presentation, the pairing is the signed
sum of incidences for that cell. An incidence uses its parent's coefficient and its own
induced orientation. -/
theorem intersectionPairing_coboundaryPresentation_eq_sum_incident {k : ℕ}
    (C : FinitePolyhedralComplex h) (f : OrientedCell h k →₀ E)
    (hf : ∀ σ ∈ f.support, σ.carrier ∈ C.cells)
    {J : Set V} {v : Fin (k + 2) → V} (hmeet : (convexHull ℝ (range v) ∩ J).Nonempty)
    (ho : ∀ Q ∈ C.cellsOfCodimension (k + 1), Q ≠ J →
      Disjoint (convexHull ℝ (range v)) Q) :
    OrientedCell.intersectionPairing (R := R) v (coboundaryPresentation (R := R) f) =
      ∑ σ ∈ f.support, ∑ τ ∈ σ.boundaryFacets with τ.carrier = J,
        (τ.orientation.evalSign (fun j : Fin (k + 1) => v j.succ - v 0) : ℤ) • f σ := by
  classical
  conv_lhs => rw [← Finsupp.sum_single f]
  simp only [Finsupp.sum, map_sum, coboundaryPresentation_single,
    OrientedCell.intersectionPairing_single]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun τ hτ => ?_
  by_cases he : τ.carrier = J
  · rw [ite_eq_left he, OrientedCell.intersectionIndex_of_nonempty (he ▸ hmeet)]
  · rw [ite_eq_right he, OrientedCell.intersectionIndex_of_disjoint
      (ho τ.carrier (σ.mem_cellsOfCodimension_of_mem_boundaryFacets C (hf σ hσ) hτ) he), zero_smul]

/-- Local Stokes for a finite wall presentation near a joint, uniformly over the wall
coefficients' finite support. The signed boundary pairing on the triangle equals
the sum of pairings on the three oriented boundary edges. -/
theorem exists_ball_intersectionPairing_coboundaryPresentation_eq_sum_succAbove
    (C : FinitePolyhedralComplex h) (f : OrientedCell h 1 →₀ E)
    (hf : ∀ σ ∈ f.support, σ.carrier ∈ C.cells)
    {J : Set V} (hJ : J ∈ C.joints) {p : V} (hp : p ∈ intrinsicInterior ℝ J) :
    ∃ ε > 0, ∀ s : Affine.Triangle ℝ V, p ∈ s.interior →
      IsCompl (affineSpan ℝ J).direction (vectorSpan ℝ (range s.points)) →
      convexHull ℝ (range s.points) ⊆ Metric.ball p ε →
      (∀ σ ∈ f.support, ∀ j, s.points j ∉ σ.carrier) →
      OrientedCell.intersectionPairing (R := R) s.points (coboundaryPresentation (R := R) f) =
        ∑ m : Fin 3, (-1 : ℤ) ^ (m : ℕ) •
          OrientedCell.intersectionPairing (R := R) (s.points ∘ m.succAbove) f := by
  classical
  choose r hr hlocal using fun σ : f.support =>
    σ.val.exists_ball_sum_intersectionIndex_boundaryFacets_eq_sum_succAbove_at_joint
      C (hf σ σ.property) hJ hp
  have hnear : ∀ᶠ y in 𝓝 p, ∀ σ : f.support, y ∈ Metric.ball p (r σ) :=
    eventually_all.mpr fun σ => Metric.ball_mem_nhds p (hr σ)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hnear
  refine ⟨ε, hε, fun s hps hT hs hv => ?_⟩
  have hstokes (σ : OrientedCell h 1) (hσ : σ ∈ f.support) :=
    hlocal ⟨σ, hσ⟩ s hps hT (fun y hy => hball (hs hy) ⟨σ, hσ⟩) (hv σ hσ)
  conv_lhs => rw [← Finsupp.sum_single f]
  simp only [Finsupp.sum, map_sum, coboundaryPresentation_single,
    OrientedCell.intersectionPairing_single]
  simp only [OrientedCell.intersectionPairing_apply, Finsupp.sum, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  rw [← Finset.sum_smul, hstokes σ hσ, Finset.sum_smul]
  simp only [mul_smul]

/-- A small meridian computes the joint incidence of a finite wall presentation
by the signed edge sum. Its filled triangle is transverse to the entire
boundary presentation. Its pairing agrees with any cochain-equivalent presentation
that is weakly transverse to the same triangle. -/
theorem exists_ball_sum_incident_eq_sum_succAbove
    (C : FinitePolyhedralComplex h) (f : OrientedCell h 1 →₀ E)
    (hf : ∀ σ ∈ f.support, σ.carrier ∈ C.cells)
    {J : Set V} (hJ : J ∈ C.joints) {p : V} (hp : p ∈ intrinsicInterior ℝ J) :
    ∃ ε > 0, ∀ s : Affine.Triangle ℝ V, p ∈ s.interior →
      IsCompl (affineSpan ℝ J).direction (vectorSpan ℝ (range s.points)) →
      convexHull ℝ (range s.points) ⊆ Metric.ball p ε →
      (∀ σ ∈ f.support, ∀ j, s.points j ∉ σ.carrier) →
      (∀ τ ∈ (coboundaryPresentation (R := R) f).support, τ.IsTransverse s.points) ∧
      (∑ σ ∈ f.support, ∑ τ ∈ σ.boundaryFacets with τ.carrier = J,
        (τ.orientation.evalSign (fun j : Fin 2 => s.points j.succ - s.points 0) : ℤ) • f σ) =
        ∑ m : Fin 3, (-1 : ℤ) ^ (m : ℕ) •
          OrientedCell.intersectionPairing (R := R) (s.points ∘ m.succAbove) f := by
  classical
  obtain ⟨ε, hε, hstokes⟩ :=
    exists_ball_intersectionPairing_coboundaryPresentation_eq_sum_succAbove (R := R) C f hf hJ hp
  obtain ⟨r, hr, _, hfront, hother, _⟩ := C.exists_ball_inter_support_codimensionGE_eq hJ hp
  refine ⟨min ε r, lt_min hε hr, fun s hps hT hs hv => ?_⟩
  have hsr := hs.trans (Metric.ball_subset_ball (min_le_right ε r))
  have ho : ∀ Q ∈ C.joints, Q ≠ J → Disjoint (convexHull ℝ (range s.points)) Q :=
    fun Q hQ hn =>
      (hother Q (C.cellsOfCodimension_subset_cells_codimensionGE 2 hQ) hn).mono_left hsr
  have hphull : p ∈ convexHull ℝ (range s.points) := by
    rw [s.convexHull_eq_closedInterior]
    exact s.interior_subset_closedInterior hps
  refine ⟨fun τ hτ => ?_, ?_⟩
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
      have hface : convexHull ℝ (range (s.points ∘ j.succAbove)) =
          (s.faceOpposite j).closedInterior := by
        rw [← Affine.Simplex.convexHull_eq_closedInterior,
          Affine.Simplex.range_faceOpposite_points, range_comp, Fin.range_succAbove]
      have heq : x = p := huniq
        ⟨convexHull_subset_affineSpan _ (convexHull_mono (range_comp_subset_range _ _) hx),
          subset_affineSpan ℝ _ (he ▸ hxτ)⟩
        ⟨convexHull_subset_affineSpan _ hphull, subset_affineSpan ℝ _ (intrinsicInterior_subset hp)⟩
      exact Set.disjoint_left.mp (s.disjoint_interior_closedInterior_faceOpposite j) hps
        (heq ▸ hface ▸ hx)
    · exact τ.isTransverse_of_disjoint
        (ho _ (σ.mem_cellsOfCodimension_of_mem_boundaryFacets C (hf σ hσ) hτ') hn)
  · rw [← intersectionPairing_coboundaryPresentation_eq_sum_incident (R := R) C f hf
      ⟨p, hphull, intrinsicInterior_subset hp⟩ ho]
    exact hstokes s hps hT (hs.trans (Metric.ball_subset_ball (min_le_left ε r))) hv

end PolyhedralCochain

end TauCeti
