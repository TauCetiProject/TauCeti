/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothTriangulation.Chart.Step
public import TauCeti.Topology.Triangulable.FiniteCWType
import TauCeti.Analysis.Convex.SimplicialComplex.Neighborhood
import TauCeti.Geometry.Manifold.ExtChartAt

/-!
# Smooth triangulations of compact manifolds without boundary

This file runs the induction of Whitehead's and Munkres' construction of a smooth triangulation
over a finite cover by chart simplices, and proves that every compact Hausdorff `Cⁿ` manifold
without boundary, `1 ≤ n`, has a smooth triangulation by a complex with finitely many vertices.
Such a manifold, when nonempty, is modelled on a finite-dimensional real normed space by Riesz's
theorem (`FiniteDimensional.of_locallyCompact_manifold`).

Around every point `x` of `M` there is a finite geometric complex `P` in the target of the
extended chart `φ` at `x` such that a closed ball `D` about `φ x` lies in the interior of `|P|`.
Finitely many of the sets `φ⁻¹(D)` cover a compact set `C`. Starting from the empty complex, one
chart step (`TauCeti.IsStarMImmersion.exists_isStarMImmersion_subset_interior_range`) for each of
them gives an injective star immersion of a complex on finitely many points of `M` whose image has
`C` in its interior (`TauCeti.exists_isStarMImmersion_subset_interior_range`). For `C = M` the
star immersion is onto, so it is a homeomorphism from the compact realization, and a smooth
triangulation of `M` (`TauCeti.exists_isSmoothTriangulation`).

Passing to a fine edgewise subdivision, the triangulation can be chosen subordinate to any open
cover of `M` (`TauCeti.exists_isSmoothTriangulation_forall_range_subset`). Forgetting smoothness,
a compact Hausdorff `C¹` manifold without boundary is triangulable
(`TauCeti.isTriangulable_of_isManifold`), so it has finite CW type
(`TauCeti.finiteCWType_of_isManifold`): it is homotopy equivalent to a finite CW complex, so
its Euler characteristic is defined.

## Main results

* `TauCeti.exists_isStarMImmersion_subset_interior_range`: on a Hausdorff manifold without
  boundary, every compact set lies in the interior of the image of an injective star immersion of
  a complex on finitely many points of `M`.
* `TauCeti.exists_isSmoothTriangulation`: **Cairns–Whitehead for compact manifolds without
  boundary.** A compact Hausdorff `Cⁿ` manifold without boundary, `1 ≤ n`, has a `C^(min n ∞)`
  triangulation by a complex on finitely many points of `M`.
* `TauCeti.exists_isSmoothTriangulation_forall_range_subset`: such a triangulation may be chosen
  with every closed simplex mapped into a member of a prescribed open cover.
* `TauCeti.isTriangulable_of_isManifold`, `TauCeti.finiteCWType_of_isManifold`: a compact
  Hausdorff `C¹` manifold without boundary is triangulable and has finite CW type.

## References

* J. Munkres, *Elementary Differential Topology*, Annals of Math. Studies 54 (1966), Chapter II,
  Theorem 10.6.
* J. H. C. Whitehead, *On C¹-complexes*, Ann. of Math. 41 (1940), 809–824.
* S. S. Cairns, *Triangulation of the manifold of class one*, Bull. Amer. Math. Soc. 41 (1935),
  549–552.
-/

public section

open Set Function AbstractSimplicialComplex Topology TauCeti.SetLike
open scoped Manifold ContDiff

namespace TauCeti

universe u v

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] {n : WithTop ℕ∞}

/-- **Chart simplices.** On a manifold without boundary modelled on a finite-dimensional real
normed space, some closed ball of positive radius about the chart image of every point `x` lies
in the interior of the space of a finite geometric complex `P` contained in the target of the
extended chart at `x`. These are the data of one chart step. -/
private theorem exists_chartSimplex [FiniteDimensional ℝ E] [I.Boundaryless] (x : M) :
    ∃ (P : Geometry.SimplicialComplex ℝ E) (r : ℝ), P.faces.Finite ∧
      P.space ⊆ (extChartAt I x).target ∧ 0 < r ∧
      Metric.closedBall (extChartAt I x x) r ⊆ interior P.space := by
  obtain ⟨P, hP, hPx, hPt⟩ := Geometry.SimplicialComplex.exists_finite_space_mem_nhds_subset
    ((isOpen_extChartAt_target (I := I) x).mem_nhds (mem_extChartAt_target x))
  obtain ⟨r, hr, hrP⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (interior_mem_nhds.mpr hPx)
  exact ⟨P, r, hP, hPt, hr, hrP⟩

/-- **Embedded complexes around compact sets.** On a Hausdorff `Cⁿ` manifold without boundary,
`1 ≤ n`, modelled on a finite-dimensional real normed space, every compact set `C` lies in the
interior of the image of an injective `C^(min n ∞)` star immersion of a complex on finitely many
points of `M`. -/
theorem exists_isStarMImmersion_subset_interior_range [FiniteDimensional ℝ E] [I.Boundaryless]
    [T2Space M] [IsManifold I n M] (hn : 1 ≤ n) {C : Set M} (hC : IsCompact C) :
    ∃ (V : Set M) (K : AbstractSimplicialComplex V) (H : Realization K → M),
      Finite V ∧ IsStarMImmersion I (min n ∞) H ∧ Injective H ∧ C ⊆ interior (range H) := by
  classical
  have : IsManifold I (min n ∞) M := IsManifold.of_le (min_le_left _ _)
  have hn' : 1 ≤ min n ∞ := le_min hn (by exact_mod_cast le_top)
  have : ProperSpace E := FiniteDimensional.proper_real E
  choose P r hP hPt hr hrP using fun x : M => exists_chartSimplex (I := I) x
  -- The pieces `A x = φₓ⁻¹(D x)`, for the closed balls `D x`, are compact neighbourhoods of `x`.
  set A := fun x : M => (extChartAt I x).symm '' Metric.closedBall (extChartAt I x x) (r x)
  have hDt (x : M) : Metric.closedBall (extChartAt I x x) (r x) ⊆ (extChartAt I x).target :=
    (hrP x).trans (interior_subset.trans (hPt x))
  have hAc (x : M) : IsCompact (A x) := isCompact_extChartAt_symm_image_closedBall (hDt x)
  have hAx (x : M) : A x ∈ 𝓝 x := extChartAt_symm_image_closedBall_mem_nhds (hr x)
  obtain ⟨t, -, hCt⟩ := hC.elim_nhds_subcover A fun x _ => hAx x
  -- Add the pieces one chart step at a time, starting from the empty complex.
  suffices ∀ t : Finset M, ∃ (V : Set M) (K : AbstractSimplicialComplex V)
      (H : Realization K → M), Finite V ∧ IsStarMImmersion I (min n ∞) H ∧ Injective H ∧
        ⋃ x ∈ t, A x ⊆ interior (range H) by
    obtain ⟨V, K, H, hV, hH, hHi, hHt⟩ := this t
    exact ⟨V, K, H, hV, hH, hHi, hCt.trans hHt⟩
  intro t
  induction t using Finset.induction_on with
  | empty =>
    exact ⟨∅, ⊤, isEmptyElim, inferInstance, isStarMImmersion_of_isEmpty _,
      injective_of_subsingleton _, by simp⟩
  | insert a t _ ih =>
    obtain ⟨V, K, H, hV, hH, hHi, hHt⟩ := ih
    obtain ⟨V', K', H', hV', hH', hH'i, hH't⟩ := hH.exists_isStarMImmersion_subset_interior_range
      hn' hHi (t.isCompact_biUnion fun x _ => hAc x) hHt (hP a) (hPt a)
    rw [min_assoc, min_self] at hH'
    refine ⟨V', K', H', hV', hH', hH'i, ?_⟩
    rw [Finset.set_biUnion_insert, union_comm]
    exact (union_subset_union_right _ (image_mono (hrP a))).trans hH't

/-- **Cairns–Whitehead for compact manifolds without boundary.** Every compact Hausdorff `Cⁿ`
manifold `M` without boundary, `1 ≤ n`, has a `C^(min n ∞)` triangulation: a homeomorphism from
the realization of a complex on finitely many points of `M` onto `M` which is a `C^(min n ∞)`
immersion on every closed simplex. No finite-dimensionality is assumed of the model space: it
follows from compactness when `M` is nonempty. -/
theorem exists_isSmoothTriangulation [I.Boundaryless] [CompactSpace M] [T2Space M]
    [IsManifold I n M] (hn : 1 ≤ n) :
    ∃ (V : Set M) (K : AbstractSimplicialComplex V) (f : Realization K ≃ₜ M),
      Finite V ∧ IsSmoothTriangulation I (min n ∞) f := by
  obtain ⟨V, K, H, hV, hH, hHi, hHM⟩ : ∃ (V : Set M) (K : AbstractSimplicialComplex V)
      (H : Realization K → M), Finite V ∧ IsStarMImmersion I (min n ∞) H ∧ Injective H ∧
        univ ⊆ interior (range H) := by
    rcases isEmpty_or_nonempty M with hM | hM
    · exact ⟨∅, ⊤, isEmptyElim, inferInstance, isStarMImmersion_of_isEmpty _,
        injective_of_subsingleton _, fun x _ => isEmptyElim x⟩
    · -- A nonempty compact manifold is modelled on a finite-dimensional space, by Riesz.
      have := FiniteDimensional.of_locallyCompact_manifold M I
      exact exists_isStarMImmersion_subset_interior_range hn isCompact_univ
  -- An injective continuous map from a compact space onto `M` is a homeomorphism.
  let f := (hH.continuous.isClosedEmbedding hHi).isEmbedding.toHomeomorphOfSurjective
    (range_eq_univ.mp (eq_univ_of_univ_subset (hHM.trans interior_subset)))
  have hf : ⇑f = H := funext (Topology.IsEmbedding.toHomeomorphOfSurjective_apply _ _)
  exact ⟨V, K, f, hV, isSmoothTriangulation_iff.mpr fun σ => hf ▸ hH.isSimplexImmersion σ⟩

/-- **Smooth triangulations subordinate to an open cover.** Every compact Hausdorff `Cⁿ` manifold
`M` without boundary, `1 ≤ n`, has a `C^(min n ∞)` triangulation by a complex with finitely many
vertices in which every closed simplex is mapped into a member of a prescribed open cover of `M`.
-/
theorem exists_isSmoothTriangulation_forall_range_subset [I.Boundaryless] [CompactSpace M]
    [T2Space M] [IsManifold I n M] (hn : 1 ≤ n) {α : Sort*} {U : α → Set M}
    (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = univ) :
    ∃ (ι : Type u) (K : AbstractSimplicialComplex ι) (f : Realization K ≃ₜ M),
      Finite ι ∧ IsSmoothTriangulation I (min n ∞) f ∧
        ∀ σ : Face K, ∃ i, range (f ∘ faceInclusion K σ) ⊆ U i := by
  obtain ⟨V, K, f, hV, hf⟩ := exists_isSmoothTriangulation (I := I) (M := M) hn
  -- Edgewise subdivisions are defined for linearly ordered vertex types; any order will do.
  let : LinearOrder V := LinearOrder.lift' _ (Finite.equivFin V).injective
  obtain ⟨k, hk, hfk, hsub⟩ := hf.exists_edgewiseSubdivision_forall_range_subset hU hcov
  exact ⟨_, K.edgewiseSubdivision k, _, inferInstance, hfk, hsub⟩

variable (I) in
/-- **Compact smooth manifolds are triangulable.** A compact Hausdorff `C¹` manifold without
boundary is homeomorphic to the realization of a simplicial complex, whose vertex type may be
taken in any universe. -/
theorem isTriangulable_of_isManifold [I.Boundaryless] [CompactSpace M] [T2Space M]
    [IsManifold I 1 M] : IsTriangulable.{v} M := by
  obtain ⟨V, K, f, -, -⟩ := exists_isSmoothTriangulation (I := I) (M := M) (n := 1) le_rfl
  exact IsTriangulable.lift_of_compactSpace ((isTriangulable_iff.{u} M).mpr ⟨V, K, ⟨f⟩⟩)

variable (I) in
/-- **Compact smooth manifolds have finite CW type.** A compact Hausdorff `C¹` manifold without
boundary is homotopy equivalent to a finite CW complex. -/
theorem finiteCWType_of_isManifold [I.Boundaryless] [CompactSpace M] [T2Space M]
    [IsManifold I 1 M] : FiniteCWType M :=
  (isTriangulable_of_isManifold (M := M) I : IsTriangulable.{u} M).finiteCWType

end TauCeti
