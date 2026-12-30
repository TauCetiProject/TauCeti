/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Degree.Homological

/-!
# The fundamental class of a disconnected oriented manifold

A smooth orientation `o` of a manifold `M` of positive dimension determines a homological
orientation `TauCeti.Manifold.Orientation.toHomologicalOrientation`, and, for compact `M`, an
integral fundamental class. This file shows that the homological orientation is compatible with
restriction to open subsets. It follows that the fundamental class of a compact oriented manifold
is the sum of the images of the fundamental classes of the pieces of a finite open partition, so
that statements about fundamental classes reduce to connected manifolds.

## Main results

* `TauCeti.Manifold.Orientation.toHomologicalOrientation_comap`,
  `TauCeti.Manifold.Orientation.toHomologicalOrientation_restrict`: homological orientations of
  smooth orientations pull back along orientation-preserving open embeddings, in particular they
  restrict to open subsets.
* `TauCeti.Manifold.Orientation.intFundamentalClass_toHomologicalOrientation_eq_sum_restrict`: the
  integral fundamental class is the sum of those of the pieces of a finite open partition.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.3.
-/

public section

noncomputable section

open Function Module Topology TopologicalSpace
open scoped Manifold

namespace TauCeti.Manifold.Orientation

variable {M N E : Type} {H H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E H'} [J.Boundaryless]
  [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I 1 M] [ChartedSpace E M]
  [TopologicalSpace N] [T2Space N] [ChartedSpace H' N] [IsManifold J 1 N] [ChartedSpace E N]
  {n : ℕ} (hE : finrank ℝ E = n + 1)

/-- **Smooth and homological orientations pull back alike.** If an open embedding `j` preserves the
smooth orientations `o` and `o'`, the homological orientation of `o` is the pullback along `j` of
that of `o'`. -/
theorem toHomologicalOrientation_comap
    (o : Manifold.Orientation I M (Fin (n + 1))) (o' : Manifold.Orientation J N (Fin (n + 1)))
    {j : M → N} (hj : IsOpenEmbedding j) (ho : ∀ x, IsOrientationPreservingAt o o' j x) :
    o.toHomologicalOrientation hE = (o'.toHomologicalOrientation hE).comap hj := by
  refine HomologicalOrientation.ext fun x ↦ (hj.localOrientationEquiv x (n + 1)).injective ?_
  rw [HomologicalOrientation.localOrientationEquiv_comap_apply]
  apply Subtype.ext
  rw [IsOpenEmbedding.coe_localOrientationEquiv, localHomologyIsoOfIsOpenEmbedding_hom]
  exact localHomologyMap_toHomologicalOrientation_of_isOrientationPreservingAt hE hE o o'
    ⟨j, hj.continuous⟩ rfl _ (ho x)

/-- The homological orientation of the restriction of a smooth orientation to an open subset is
the restriction of the homological orientation. -/
@[simp]
theorem toHomologicalOrientation_restrict (o : Manifold.Orientation I M (Fin (n + 1)))
    (U : Opens M) :
    (o.restrict U).toHomologicalOrientation (M := U) hE =
      (o.toHomologicalOrientation hE).comap (M := U) U.isOpenEmbedding' :=
  toHomologicalOrientation_comap (M := U) hE _ _ U.isOpenEmbedding'
    (o.isOrientationPreservingAt_restrict U)

/-- **The fundamental class of a smooth orientation over an open partition.** If a compact oriented
manifold `M` of positive dimension is the union of finitely many pairwise disjoint open subsets
`U i`, for instance of its connected components, its integral fundamental class is the sum of the
images of the fundamental classes of the `U i`, with their restricted orientations. -/
theorem intFundamentalClass_toHomologicalOrientation_eq_sum_restrict [CompactSpace M] {ι : Type*}
    [Fintype ι] (o : Manifold.Orientation I M (Fin (n + 1))) {U : ι → Opens M}
    [∀ i, CompactSpace (U i)] (hU : Pairwise (Disjoint on U)) (hM : ⨆ i, U i = ⊤) :
    (o.toHomologicalOrientation hE).intFundamentalClass hE = ∑ i,
      ContinuousMap.singularHomologyMap ℤ (n + 1) (ContinuousMap.subtypeVal (U i : Set M))
        (((o.restrict (U i)).toHomologicalOrientation (M := U i) hE).intFundamentalClass hE) := by
  have hr (i : ι) : Set.range (ContinuousMap.subtypeVal (U i : Set M)) = U i := Subtype.range_coe
  simp only [toHomologicalOrientation_restrict]
  rw [HomologicalOrientation.intFundamentalClass_def,
    HomologicalOrientation.fundamentalClass_eq_sum_mapFundamentalClass_comap _ hE
      (N := fun i ↦ U i) (j := fun i ↦ ContinuousMap.subtypeVal (U i : Set M))
      (fun i ↦ (U i).isOpenEmbedding')
      (fun i k hik ↦ by simpa only [hr] using Opens.coe_disjoint.2 (hU hik))
      fun x ↦ (Opens.mem_iSup.1 (hM ▸ Opens.mem_top x)).imp fun i hi ↦ ⟨⟨x, hi⟩, rfl⟩]
  exact (map_sum _ _ _).trans (Finset.sum_congr rfl fun i _ ↦
    HomologicalOrientation.map_uliftIntIso_mapFundamentalClass _ hE _)

end TauCeti.Manifold.Orientation
