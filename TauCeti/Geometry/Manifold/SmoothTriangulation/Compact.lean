/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Star.Basic
public import TauCeti.Geometry.Manifold.SmoothTriangulation.Chart.Step
public import TauCeti.Topology.Triangulable.Vertices
import Mathlib.Geometry.Manifold.Metrizable
import TauCeti.Analysis.Convex.SimplicialComplex.Neighborhood

/-!
# Smooth triangulations of compact manifolds

This file runs the induction of Whitehead's and Munkres' construction of a smooth triangulation
over a finite cover by chart polyhedra, and proves that every compact Hausdorff `Cⁿ` manifold,
`1 ≤ n`, whose model has range a closed half-space `{y | c ≤ ℓ y}`, as for Mathlib's `𝓡∂ d`, has
a smooth triangulation by a complex with finitely many vertices. For `ℓ = 0` and `c = 0` the model
range is the whole model space, and the manifold has no boundary. Such a manifold, when nonempty,
is modelled on a finite-dimensional real normed space by Riesz's theorem
(`FiniteDimensional.of_locallyCompact_manifold`).

Around every point `x` of `M`, on the boundary or not, there is a finite geometric complex `P` in
the target of the extended chart `φ` at `x`, a simplex in the half-space with all of its faces,
such that `φ⁻¹(|P|)` is a neighbourhood of `x`. Finitely many compact neighbourhoods inside the
interiors of these sets cover a compact set `C`. Starting from the empty complex, one chart step
(`TauCeti.IsStarMImmersion.exists_isStarMImmersion_subset_interior_range_of_range_eq`) for each of
them gives an injective star immersion of a complex on finitely many points of `M` whose image has
`C` in its interior (`TauCeti.exists_isStarMImmersion_subset_interior_range_of_range_eq`). Each
step preserves the boundary invariant: a point is sent to the boundary of `M` exactly when every
vertex of its carrier is. For `C = M` the star immersion is onto, so it is a homeomorphism from
the compact realization, and a smooth triangulation of `M` meeting the boundary in a full
subcomplex (`TauCeti.exists_isSmoothTriangulation_of_range_eq`).

Passing to a fine edgewise subdivision, the triangulation can be chosen subordinate to any open
cover of `M`, still meeting the boundary in a full subcomplex
(`TauCeti.exists_isSmoothTriangulation_forall_range_subset_of_range_eq`). A cover by balls of
half a Lebesgue number of a given open cover makes the triangulation map every closed vertex star
into a member of that cover
(`TauCeti.exists_isSmoothTriangulation_forall_mapsTo_closedStar_of_range_eq`). Forgetting
smoothness, a compact Hausdorff `C¹` manifold modelled on a half-space is triangulable
(`TauCeti.isTriangulable_of_isManifold_of_range_eq`), so it has finite CW type by
`TauCeti.IsTriangulable.finiteCWType`: it is homotopy equivalent to a finite CW complex, so its
Euler characteristic is defined.

## Main results

* `TauCeti.exists_isStarMImmersion_subset_interior_range_of_range_eq`: on a Hausdorff manifold
  modelled on a half-space, every compact set lies in the interior of the image of an injective
  star immersion of a complex on finitely many points of `M`, which meets the boundary in a full
  subcomplex.
* `TauCeti.exists_isSmoothTriangulation_of_range_eq`: **Cairns–Whitehead for compact manifolds
  modelled on a half-space.** A compact Hausdorff `Cⁿ` manifold, `1 ≤ n`, whose model has range a
  closed half-space, has a `C^(min n ∞)` triangulation by a complex on finitely many points of `M`,
  meeting the boundary in a full subcomplex.
* `TauCeti.exists_isSmoothTriangulation_modelWithCornersEuclideanHalfSpace`: the case of compact
  manifolds with boundary modelled on Mathlib's `𝓡∂ d`.
* `TauCeti.exists_isSmoothTriangulation`: the case of compact manifolds without boundary.
* `TauCeti.exists_isSmoothTriangulation_forall_range_subset_of_range_eq`: such a triangulation
  may be chosen with every closed simplex mapped into a member of a prescribed open cover, still
  meeting the boundary in a full subcomplex.
* `TauCeti.exists_isSmoothTriangulation_forall_range_subset_modelWithCornersEuclideanHalfSpace`
  and `TauCeti.exists_isSmoothTriangulation_forall_range_subset`: the cases of `𝓡∂ d` and of
  manifolds without boundary.
* `TauCeti.exists_isSmoothTriangulation_forall_mapsTo_closedStar_of_range_eq`: the
  triangulation may be chosen with every closed vertex star mapped into a member of a prescribed
  open cover, still meeting the boundary in a full subcomplex, with the case
  `TauCeti.exists_isSmoothTriangulation_forall_mapsTo_closedStar` of manifolds without boundary.
* `TauCeti.isTriangulable_of_isManifold_of_range_eq`: a compact Hausdorff `C¹` manifold modelled
  on a half-space is triangulable, with the cases
  `TauCeti.isTriangulable_of_isManifold_modelWithCornersEuclideanHalfSpace` of `𝓡∂ d` and
  `TauCeti.isTriangulable_of_isManifold` without boundary.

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
  {ℓ : E →L[ℝ] ℝ} {c : ℝ}

/-- **Chart polyhedra.** On a manifold modelled on a closed half-space `{y | c ≤ ℓ y}` of a
finite-dimensional real normed space, every point `x`, in the interior or on the boundary, has a
finite geometric complex `P` in the target of the extended chart at `x` whose image under the
inverse chart is a neighbourhood of `x`. These are the data of one chart step. -/
private theorem exists_chartPolyhedron [FiniteDimensional ℝ E] (hI : range I = {y | c ≤ ℓ y})
    (x : M) :
    ∃ P : Geometry.SimplicialComplex ℝ E, P.faces.Finite ∧
      P.space ⊆ (extChartAt I x).target ∧ (extChartAt I x).symm '' P.space ∈ 𝓝 x := by
  obtain ⟨t, ht, htT⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
    (extChartAt_target_mem_nhdsWithin (I := I) x)
  have hx : extChartAt I x x ∈ {y | c ≤ ℓ y} :=
    hI ▸ extChartAt_target_subset_range x (mem_extChartAt_target x)
  obtain ⟨P, hP, hPx, hPt⟩ := Geometry.SimplicialComplex.exists_finite_space_mem_nhdsWithin_subset
    hx ht
  rw [← hI] at hPx hPt
  refine ⟨P, hP, hPt.trans htT, ?_⟩
  rw [← map_extChartAt_symm_nhdsWithin_range (I := I) x]
  exact Filter.image_mem_map hPx

/-- **Embedded complexes around compact sets.** Let `M` be a Hausdorff `Cⁿ` manifold, `1 ≤ n`,
modelled on a finite-dimensional real normed space, with model range the closed half-space
`{y | c ≤ ℓ y}`; for `ℓ = 0` and `c = 0` this is a manifold without boundary. Every compact set
`C` lies in the interior of the image of an injective `C^(min n ∞)` star immersion of a complex on
finitely many points of `M` which sends a point to the boundary of `M` exactly when it sends every
vertex of its carrier there. -/
theorem exists_isStarMImmersion_subset_interior_range_of_range_eq [FiniteDimensional ℝ E]
    [T2Space M] [IsManifold I n M] (hn : 1 ≤ n) (hI : range I = {y | c ≤ ℓ y}) {C : Set M}
    (hC : IsCompact C) :
    ∃ (V : Set M) (K : AbstractSimplicialComplex V) (F : Realization K → M),
      Finite V ∧ IsStarMImmersion I (min n ∞) F ∧ Injective F ∧
      (∀ x, F x ∈ I.boundary M ↔ ∀ v ∈ x.val.support, F (vertex K v) ∈ I.boundary M) ∧
      C ⊆ interior (range F) := by
  classical
  have : IsManifold I (min n ∞) M := IsManifold.of_le (min_le_left _ _)
  have hn' : 1 ≤ min n ∞ := le_min hn (by exact_mod_cast le_top)
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  choose P hP hPt hPx using fun x : M => exists_chartPolyhedron (I := I) hI x
  -- Compact neighbourhoods `A x` of the points `x`, inside the interiors of the polyhedra.
  have hPi (x : M) : interior ((extChartAt I x).symm '' (P x).space) ∈ 𝓝 x :=
    isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr (hPx x))
  choose A hAx hAP hAc using fun x : M => local_compact_nhds (hPi x)
  obtain ⟨t, -, hCt⟩ := hC.elim_nhds_subcover A fun x _ => hAx x
  -- Add the pieces one chart step at a time, starting from the empty complex.
  suffices ∀ t : Finset M, ∃ (V : Set M) (K : AbstractSimplicialComplex V)
      (F : Realization K → M), Finite V ∧ IsStarMImmersion I (min n ∞) F ∧ Injective F ∧
        (∀ x, F x ∈ I.boundary M ↔ ∀ v ∈ x.val.support, F (vertex K v) ∈ I.boundary M) ∧
        ⋃ x ∈ t, A x ⊆ interior (range F) by
    obtain ⟨V, K, F, hV, hF, hFi, hFbd, hFt⟩ := this t
    exact ⟨V, K, F, hV, hF, hFi, hFbd, hCt.trans hFt⟩
  intro t
  induction t using Finset.induction_on with
  | empty =>
    exact ⟨∅, ⊤, isEmptyElim, inferInstance, isStarMImmersion_of_isEmpty _,
      injective_of_subsingleton _, isEmptyElim, by simp⟩
  | insert a t _ ih =>
    obtain ⟨V, K, F, hV, hF, hFi, hFbd, hFt⟩ := ih
    obtain ⟨V', K', F', hV', hF', hF'i, hF'bd, hF't⟩ :=
      hF.exists_isStarMImmersion_subset_interior_range_of_range_eq hn' hFi hI hFbd
        (t.isCompact_biUnion fun x _ => hAc x) hFt (hP a) (hPt a)
    rw [min_assoc, min_self] at hF'
    refine ⟨V', K', F', hV', hF', hF'i, hF'bd, ?_⟩
    rw [Finset.set_biUnion_insert, union_comm]
    exact (union_subset_union_right _ (hAP a)).trans hF't

/-- **Cairns–Whitehead for compact manifolds modelled on a half-space.** Let `M` be a compact
Hausdorff `Cⁿ` manifold, `1 ≤ n`, whose model has range the closed half-space `{y | c ≤ ℓ y}`, as
for Mathlib's `𝓡∂ d`; for `ℓ = 0` and `c = 0` it is a manifold without boundary. Then `M` has a
`C^(min n ∞)` triangulation: a homeomorphism from the realization of a complex on finitely many
points of `M` onto `M` which is a `C^(min n ∞)` immersion on every closed simplex. It meets the
boundary of `M` in a full subcomplex: a point is sent to the boundary exactly when every vertex of
its carrier is. No finite-dimensionality is assumed of the model space: it follows from
compactness when `M` is nonempty. -/
theorem exists_isSmoothTriangulation_of_range_eq [CompactSpace M] [T2Space M] [IsManifold I n M]
    (hn : 1 ≤ n) (hI : range I = {y | c ≤ ℓ y}) :
    ∃ (V : Set M) (K : AbstractSimplicialComplex V) (f : Realization K ≃ₜ M),
      Finite V ∧ IsSmoothTriangulation I (min n ∞) f ∧
        ∀ x, f x ∈ I.boundary M ↔ ∀ v ∈ x.val.support, f (vertex K v) ∈ I.boundary M := by
  obtain ⟨V, K, F, hV, hF, hFi, hFbd, hFM⟩ : ∃ (V : Set M) (K : AbstractSimplicialComplex V)
      (F : Realization K → M), Finite V ∧ IsStarMImmersion I (min n ∞) F ∧ Injective F ∧
        (∀ x, F x ∈ I.boundary M ↔ ∀ v ∈ x.val.support, F (vertex K v) ∈ I.boundary M) ∧
        univ ⊆ interior (range F) := by
    rcases isEmpty_or_nonempty M with hM | hM
    · exact ⟨∅, ⊤, isEmptyElim, inferInstance, isStarMImmersion_of_isEmpty _,
        injective_of_subsingleton _, isEmptyElim, fun x _ => isEmptyElim x⟩
    · -- A nonempty compact manifold is modelled on a finite-dimensional space, by Riesz.
      have := FiniteDimensional.of_locallyCompact_manifold M I
      exact exists_isStarMImmersion_subset_interior_range_of_range_eq hn hI isCompact_univ
  -- An injective continuous map from a compact space onto `M` is a homeomorphism.
  let f := (hF.continuous.isClosedEmbedding hFi).isEmbedding.toHomeomorphOfSurjective
    (range_eq_univ.mp (eq_univ_of_univ_subset (hFM.trans interior_subset)))
  have hf : ⇑f = F := funext (Topology.IsEmbedding.toHomeomorphOfSurjective_apply _ _)
  exact ⟨V, K, f, hV, isSmoothTriangulation_iff.mpr fun σ => hf ▸ hF.isSimplexImmersion σ,
    hf ▸ hFbd⟩

/-- **Cairns–Whitehead for compact manifolds with boundary.** Every compact Hausdorff `Cⁿ`
manifold `M`, `1 ≤ n`, modelled on Mathlib's half-space `𝓡∂ d`, has a `C^(min n ∞)` triangulation
by a complex on finitely many points of `M`, which meets the boundary of `M` in a full
subcomplex: a point is sent to the boundary exactly when every vertex of its carrier is. -/
theorem exists_isSmoothTriangulation_modelWithCornersEuclideanHalfSpace {d : ℕ} [NeZero d]
    {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M] [CompactSpace M]
    [T2Space M] [IsManifold (𝓡∂ d) n M] (hn : 1 ≤ n) :
    ∃ (V : Set M) (K : AbstractSimplicialComplex V) (f : Realization K ≃ₜ M),
      Finite V ∧ IsSmoothTriangulation (𝓡∂ d) (min n ∞) f ∧
        ∀ x, f x ∈ (𝓡∂ d).boundary M ↔ ∀ v ∈ x.val.support, f (vertex K v) ∈ (𝓡∂ d).boundary M :=
  exists_isSmoothTriangulation_of_range_eq hn (ℓ := EuclideanSpace.proj 0) (c := 0)
    (range_modelWithCornersEuclideanHalfSpace d)

/-- **Cairns–Whitehead for compact manifolds without boundary.** Every compact Hausdorff `Cⁿ`
manifold `M` without boundary, `1 ≤ n`, has a `C^(min n ∞)` triangulation: a homeomorphism from
the realization of a complex on finitely many points of `M` onto `M` which is a `C^(min n ∞)`
immersion on every closed simplex. No finite-dimensionality is assumed of the model space: it
follows from compactness when `M` is nonempty. -/
theorem exists_isSmoothTriangulation [I.Boundaryless] [CompactSpace M] [T2Space M]
    [IsManifold I n M] (hn : 1 ≤ n) :
    ∃ (V : Set M) (K : AbstractSimplicialComplex V) (f : Realization K ≃ₜ M),
      Finite V ∧ IsSmoothTriangulation I (min n ∞) f := by
  obtain ⟨V, K, f, hV, hf, -⟩ := exists_isSmoothTriangulation_of_range_eq (I := I) (M := M) hn
    (ℓ := 0) (c := 0) (by simp [I.range_eq_univ])
  exact ⟨V, K, f, hV, hf⟩

/-- **Smooth triangulations subordinate to an open cover.** Every compact Hausdorff `Cⁿ` manifold
`M`, `1 ≤ n`, whose model has range the closed half-space `{y | c ≤ ℓ y}` (the whole model space
for `ℓ = 0` and `c = 0`), has a `C^(min n ∞)` triangulation by a complex with finitely many
vertices in which every closed simplex is mapped into a member of a prescribed open cover of `M`.
It meets the boundary of `M` in a full subcomplex: a point is sent to the boundary exactly when
every vertex of its carrier is. -/
theorem exists_isSmoothTriangulation_forall_range_subset_of_range_eq [CompactSpace M] [T2Space M]
    [IsManifold I n M] (hn : 1 ≤ n) (hI : range I = {y | c ≤ ℓ y}) {α : Sort*} {U : α → Set M}
    (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = univ) :
    ∃ (ι : Type u) (K : AbstractSimplicialComplex ι) (f : Realization K ≃ₜ M),
      Finite ι ∧ IsSmoothTriangulation I (min n ∞) f ∧
        (∀ σ : Face K, ∃ i, range (f ∘ faceInclusion K σ) ⊆ U i) ∧
        ∀ x, f x ∈ I.boundary M ↔ ∀ v ∈ x.val.support, f (vertex K v) ∈ I.boundary M := by
  obtain ⟨V, K, f, hV, hf, hfbd⟩ := exists_isSmoothTriangulation_of_range_eq (I := I) (M := M) hn hI
  -- Edgewise subdivisions are defined for linearly ordered vertex types; any order will do.
  let : LinearOrder V := LinearOrder.lift' _ (Finite.equivFin V).injective
  obtain ⟨k, hk, hfk, hsub⟩ := hf.exists_edgewiseSubdivision_forall_range_subset hU hcov
  refine ⟨_, K.edgewiseSubdivision k, _, inferInstance, hfk, hsub, fun x => ?_⟩
  -- The edgewise realization map is linear on simplices, so it keeps the boundary invariant.
  simp only [Homeomorph.trans_apply, edgewiseSubdivisionRealizationHomeomorph_apply]
  exact iff_forall_mem_support_of_val_eq_linearExtension (P := (f · ∈ I.boundary M)) hfbd
    val_edgewiseSubdivisionRealizationMap_eq_linearExtension x

/-- **Smooth triangulations subordinate to an open cover, with boundary.** Every compact Hausdorff
`Cⁿ` manifold `M`, `1 ≤ n`, modelled on Mathlib's half-space `𝓡∂ d`, has a `C^(min n ∞)`
triangulation by a complex with finitely many vertices in which every closed simplex is mapped
into a member of a prescribed open cover of `M`, and which meets the boundary of `M` in a full
subcomplex. -/
theorem exists_isSmoothTriangulation_forall_range_subset_modelWithCornersEuclideanHalfSpace
    {d : ℕ} [NeZero d] {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
    [CompactSpace M] [T2Space M] [IsManifold (𝓡∂ d) n M] (hn : 1 ≤ n) {α : Sort*}
    {U : α → Set M} (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = univ) :
    ∃ (ι : Type u) (K : AbstractSimplicialComplex ι) (f : Realization K ≃ₜ M),
      Finite ι ∧ IsSmoothTriangulation (𝓡∂ d) (min n ∞) f ∧
        (∀ σ : Face K, ∃ i, range (f ∘ faceInclusion K σ) ⊆ U i) ∧
        ∀ x, f x ∈ (𝓡∂ d).boundary M ↔ ∀ v ∈ x.val.support, f (vertex K v) ∈ (𝓡∂ d).boundary M :=
  exists_isSmoothTriangulation_forall_range_subset_of_range_eq hn (ℓ := EuclideanSpace.proj 0)
    (c := 0) (range_modelWithCornersEuclideanHalfSpace d) hU hcov

/-- **Smooth triangulations subordinate to an open cover, without boundary.** Every compact
Hausdorff `Cⁿ` manifold `M` without boundary, `1 ≤ n`, has a `C^(min n ∞)` triangulation by a
complex with finitely many vertices in which every closed simplex is mapped into a member of a
prescribed open cover of `M`. -/
theorem exists_isSmoothTriangulation_forall_range_subset [I.Boundaryless] [CompactSpace M]
    [T2Space M] [IsManifold I n M] (hn : 1 ≤ n) {α : Sort*} {U : α → Set M}
    (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = univ) :
    ∃ (ι : Type u) (K : AbstractSimplicialComplex ι) (f : Realization K ≃ₜ M),
      Finite ι ∧ IsSmoothTriangulation I (min n ∞) f ∧
        ∀ σ : Face K, ∃ i, range (f ∘ faceInclusion K σ) ⊆ U i := by
  obtain ⟨ι, K, f, hι, hf, hsub, -⟩ :=
    exists_isSmoothTriangulation_forall_range_subset_of_range_eq (I := I) (M := M) hn
      (ℓ := 0) (c := 0) (by simp [I.range_eq_univ]) hU hcov
  exact ⟨ι, K, f, hι, hf, hsub⟩

-- The vertex type is existential, so its closed stars use classical decidable equality.
open Classical in
/-- **Star-fine smooth triangulations.** Every compact Hausdorff `Cⁿ` manifold `M`, `1 ≤ n`, whose
model has range the closed half-space `{y | c ≤ ℓ y}` (the whole model space for `ℓ = 0` and
`c = 0`), has a `C^(min n ∞)` triangulation `f` by a complex with finitely many vertices in which
`f` maps every closed vertex star into a member of a prescribed open cover of `M`. It meets the
boundary of `M` in a full subcomplex: a point is sent to the boundary exactly when every vertex of
its carrier is. -/
theorem exists_isSmoothTriangulation_forall_mapsTo_closedStar_of_range_eq [CompactSpace M]
    [T2Space M] [IsManifold I n M] (hn : 1 ≤ n) (hI : range I = {y | c ≤ ℓ y}) {α : Sort*}
    {U : α → Set M} (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = univ) :
    ∃ (ι : Type u) (K : AbstractSimplicialComplex ι) (f : Realization K ≃ₜ M),
      Finite ι ∧ IsSmoothTriangulation I (min n ∞) f ∧
        (∀ v, ∃ i, MapsTo f (K.closedStarRealization {v}) (U i)) ∧
        ∀ x, f x ∈ I.boundary M ↔ ∀ v ∈ x.val.support, f (vertex K v) ∈ I.boundary M := by
  rcases isEmpty_or_nonempty M with hM | hM
  · -- The empty manifold is triangulated by a complex without vertices.
    obtain ⟨V, K, f, hV, hf, hfbd⟩ := exists_isSmoothTriangulation_of_range_eq (I := I) (M := M)
      hn hI
    exact ⟨V, K, f, hV, hf, fun v => isEmptyElim (f (vertex K v)), hfbd⟩
  -- A nonempty compact manifold is modelled on a finite-dimensional space, so it is metrizable.
  have := FiniteDimensional.of_locallyCompact_manifold M I
  have := Manifold.metrizableSpace I M
  let := TopologicalSpace.metrizableSpaceMetric M
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric isCompact_univ hU hcov.ge
  obtain ⟨ι, K, f, hι, hf, hsub, hfbd⟩ :=
    exists_isSmoothTriangulation_forall_range_subset_of_range_eq (I := I) (M := M) hn hI
      (U := fun y : M => Metric.ball y (δ / 2)) (fun _ => Metric.isOpen_ball)
      (eq_univ_of_forall fun y => mem_iUnion.mpr ⟨y, Metric.mem_ball_self (half_pos hδ)⟩)
  refine ⟨ι, K, f, hι, hf, fun v => ?_, hfbd⟩
  obtain ⟨i, hi⟩ := hball (f (vertex K v)) (mem_univ _)
  refine ⟨i, fun x hx => hi ?_⟩
  -- `x` and the vertex `v` lie in one closed simplex, which `f` maps into a ball of radius `δ / 2`.
  let σ : Face K := ⟨x.val.support ∪ {v}, K.mem_closedStarRealization_iff.mp hx⟩
  obtain ⟨y, hy⟩ := hsub σ
  have hmem (z : Realization K) (hz : z.val.support ⊆ σ.val) : f z ∈ Metric.ball y (δ / 2) := by
    obtain ⟨w, rfl⟩ := (mem_range_faceInclusion_iff K σ z).mpr hz
    exact hy ⟨w, rfl⟩
  have h₁ := hmem x Finset.subset_union_left
  have h₂ := hmem (vertex K v) (by rw [support_vertex]; exact Finset.subset_union_right)
  rw [Metric.mem_ball] at h₁ h₂ ⊢
  linarith [dist_triangle_right (f x) (f (vertex K v)) y]

-- The vertex type is existential, so its closed stars use classical decidable equality.
open Classical in
/-- **Star-fine smooth triangulations, without boundary.** Every compact Hausdorff `Cⁿ` manifold
`M` without boundary, `1 ≤ n`, has a `C^(min n ∞)` triangulation `f` by a complex with finitely
many vertices in which `f` maps every closed vertex star into a member of a prescribed open cover
of `M`. -/
theorem exists_isSmoothTriangulation_forall_mapsTo_closedStar [I.Boundaryless] [CompactSpace M]
    [T2Space M] [IsManifold I n M] (hn : 1 ≤ n) {α : Sort*} {U : α → Set M}
    (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = univ) :
    ∃ (ι : Type u) (K : AbstractSimplicialComplex ι) (f : Realization K ≃ₜ M),
      Finite ι ∧ IsSmoothTriangulation I (min n ∞) f ∧
        ∀ v, ∃ i, MapsTo f (K.closedStarRealization {v}) (U i) := by
  obtain ⟨ι, K, f, hι, hf, hsub, -⟩ :=
    exists_isSmoothTriangulation_forall_mapsTo_closedStar_of_range_eq (I := I) (M := M) hn
      (ℓ := 0) (c := 0) (by simp [I.range_eq_univ]) hU hcov
  exact ⟨ι, K, f, hι, hf, hsub⟩

variable (I) in
/-- **Compact smooth manifolds modelled on a half-space are triangulable.** A compact Hausdorff
`C¹` manifold whose model has range the closed half-space `{y | c ≤ ℓ y}` (the whole model space
for `ℓ = 0` and `c = 0`) is homeomorphic to the realization of a simplicial complex, whose vertex
type may be taken in any universe. -/
theorem isTriangulable_of_isManifold_of_range_eq [CompactSpace M] [T2Space M] [IsManifold I 1 M]
    (hI : range I = {y | c ≤ ℓ y}) : IsTriangulable.{v} M := by
  obtain ⟨V, K, f, -, -⟩ := exists_isSmoothTriangulation_of_range_eq (I := I) (M := M) (n := 1)
    le_rfl hI
  exact IsTriangulable.lift_of_compactSpace ((isTriangulable_iff.{u} M).mpr ⟨V, K, ⟨f⟩⟩)

/-- **Compact smooth manifolds with boundary are triangulable.** A compact Hausdorff `C¹` manifold
modelled on Mathlib's half-space `𝓡∂ d` is homeomorphic to the realization of a simplicial
complex, whose vertex type may be taken in any universe. -/
theorem isTriangulable_of_isManifold_modelWithCornersEuclideanHalfSpace {d : ℕ} [NeZero d]
    {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M] [CompactSpace M]
    [T2Space M] [IsManifold (𝓡∂ d) 1 M] : IsTriangulable.{v} M :=
  isTriangulable_of_isManifold_of_range_eq (𝓡∂ d) (ℓ := EuclideanSpace.proj 0) (c := 0)
    (range_modelWithCornersEuclideanHalfSpace d)

variable (I) in
/-- **Compact smooth manifolds are triangulable.** A compact Hausdorff `C¹` manifold without
boundary is homeomorphic to the realization of a simplicial complex, whose vertex type may be
taken in any universe. -/
theorem isTriangulable_of_isManifold [I.Boundaryless] [CompactSpace M] [T2Space M]
    [IsManifold I 1 M] : IsTriangulable.{v} M :=
  isTriangulable_of_isManifold_of_range_eq I (M := M) (ℓ := 0) (c := 0)
    (by simp [I.range_eq_univ])

end TauCeti
