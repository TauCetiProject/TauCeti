/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothTriangulation.Chart.Step
import TauCeti.Analysis.Convex.SimplicialComplex.Neighborhood

/-!
# Smooth triangulations of compact manifolds without boundary

This file runs the induction of Whitehead's and Munkres' construction of a smooth triangulation
over a finite cover by chart simplices, and proves that every compact Hausdorff `Cⁿ` manifold
without boundary, `1 ≤ n`, modelled on a finite-dimensional real normed space, has a smooth
triangulation by a complex with finitely many vertices.

Around every point `x` of `M` there is a finite geometric complex `P` in the target of the
extended chart `φ` at `x`, with a bounded open neighbourhood `U` whose closure lies in the chart
target, such that `φ x` is interior to a compact set `D` in the interior of `|P|`. Finitely many of
the sets `φ⁻¹(D)` cover a compact set `C`. Starting from the empty complex, one chart step
(`TauCeti.IsStarMImmersion.exists_isStarMImmersion_subset_interior_range`) for each of them gives
an injective star immersion of a complex on finitely many points of `M` whose image has `C` in its
interior (`TauCeti.exists_isStarMImmersion_subset_interior_range`). For `C = M` the star immersion
is onto, so it is a homeomorphism from the compact realization, and a smooth triangulation of `M`
(`TauCeti.exists_isSmoothTriangulation`).

## Main results

* `TauCeti.exists_isStarMImmersion_subset_interior_range`: on a Hausdorff manifold without
  boundary, every compact set lies in the interior of the image of an injective star immersion of
  a complex on finitely many points of `M`.
* `TauCeti.exists_isSmoothTriangulation`: **Cairns–Whitehead for compact manifolds without
  boundary.** A compact Hausdorff `Cⁿ` manifold without boundary, `1 ≤ n`, modelled on a
  finite-dimensional real normed space has a `C^(min n ∞)` triangulation by a complex on finitely
  many points of `M`.

## References

* J. Munkres, *Elementary Differential Topology*, Annals of Math. Studies 54 (1966), Chapter II,
  Theorem 10.6.
* J. H. C. Whitehead, *On C¹-complexes*, Ann. of Math. 41 (1940), 809–824.
* S. S. Cairns, *Triangulation of the manifold of class one*, Bull. Amer. Math. Soc. 41 (1935),
  549–552.
-/

public section

open Set Function AbstractSimplicialComplex Topology
open scoped Manifold ContDiff

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : WithTop ℕ∞}

/-- **Chart simplices.** On a manifold without boundary modelled on a finite-dimensional real
normed space, the chart image of every point `x` is interior to a compact set `D` in the interior
of the space of a finite geometric complex `P`, which has a bounded open neighbourhood `U` whose
closure lies in the target of the extended chart at `x`. These are the data of one chart step. -/
private theorem exists_chartSimplex [FiniteDimensional ℝ E] [I.Boundaryless] (x : M) :
    ∃ (P : Geometry.SimplicialComplex ℝ E) (U D : Set E), P.faces.Finite ∧ IsOpen U ∧
      Bornology.IsBounded U ∧ P.space ⊆ U ∧ closure U ⊆ (extChartAt I x).target ∧
      IsCompact D ∧ D ⊆ interior P.space ∧ extChartAt I x x ∈ interior D := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  -- A compact neighbourhood `L` of the chart image of `x` in the open chart target.
  obtain ⟨L, hL, hxL, hLt⟩ :=
    exists_compact_subset (isOpen_extChartAt_target (I := I) x) (mem_extChartAt_target x)
  obtain ⟨P, hP, hPx, hPL⟩ :=
    Geometry.SimplicialComplex.exists_finite_space_mem_nhds_subset (isOpen_interior.mem_nhds hxL)
  obtain ⟨D, hD, hxD, hDP⟩ :=
    exists_compact_subset isOpen_interior (mem_interior_iff_mem_nhds.mpr hPx)
  exact ⟨P, interior L, D, hP, isOpen_interior, hL.isBounded.subset interior_subset, hPL,
    (closure_minimal interior_subset hL.isClosed).trans hLt, hD, hDP, hxD⟩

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
  choose P U D hP hU hUb hPU hUt hD hDP hxD using fun x : M => exists_chartSimplex (I := I) x
  -- The pieces `A x = φₓ⁻¹(D x)` are compact neighbourhoods of the points `x`.
  set A := fun x : M => (extChartAt I x).symm '' D x
  have hDt (x : M) : D x ⊆ (extChartAt I x).target :=
    (hDP x).trans (interior_subset.trans ((hPU x).trans (subset_closure.trans (hUt x))))
  have hAc (x : M) : IsCompact (A x) :=
    (hD x).image_of_continuousOn ((continuousOn_extChartAt_symm x).mono (hDt x))
  have hAx (x : M) : A x ∈ 𝓝 x := by
    filter_upwards [extChartAt_source_mem_nhds (I := I) x,
      (continuousAt_extChartAt (I := I) x).preimage_mem_nhds (mem_interior_iff_mem_nhds.mp (hxD x))]
      with y hys hyD
    exact ⟨_, hyD, (extChartAt I x).left_inv hys⟩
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
      hn' hHi (t.isCompact_biUnion fun x _ => hAc x) hHt (hP a) (hU a) (hUb a) (hPU a) (hUt a)
    rw [min_assoc, min_self] at hH'
    refine ⟨V', K', H', hV', hH', hH'i, ?_⟩
    rw [Finset.set_biUnion_insert, union_comm]
    exact (union_subset_union_right _ (image_mono (hDP a))).trans hH't

/-- **Cairns–Whitehead for compact manifolds without boundary.** Every compact Hausdorff `Cⁿ`
manifold `M` without boundary, `1 ≤ n`, modelled on a finite-dimensional real normed space, has a
`C^(min n ∞)` triangulation: a homeomorphism from the realization of a complex on finitely many
points of `M` onto `M` which is a `C^(min n ∞)` immersion on every closed simplex. -/
theorem exists_isSmoothTriangulation [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M]
    [T2Space M] [IsManifold I n M] (hn : 1 ≤ n) :
    ∃ (V : Set M) (K : AbstractSimplicialComplex V) (f : Realization K ≃ₜ M),
      Finite V ∧ IsSmoothTriangulation I (min n ∞) f := by
  obtain ⟨V, K, H, hV, hH, hHi, hHM⟩ :=
    exists_isStarMImmersion_subset_interior_range (I := I) (C := (univ : Set M)) hn isCompact_univ
  have : CompactSpace (Realization K) := K.compactSpace_realization_of_finite_faces (toFinite _)
  -- An injective continuous map from a compact space onto `M` is a homeomorphism.
  let f := (hH.continuous.isClosedEmbedding hHi).isEmbedding.toHomeomorphOfSurjective
    (range_eq_univ.mp (eq_univ_of_univ_subset (hHM.trans interior_subset)))
  have hf : ⇑f = H := funext (Topology.IsEmbedding.toHomeomorphOfSurjective_apply _ _)
  exact ⟨V, K, f, hV, isSmoothTriangulation_iff.mpr fun σ => hf ▸ hH.isSimplexImmersion σ⟩

end TauCeti
