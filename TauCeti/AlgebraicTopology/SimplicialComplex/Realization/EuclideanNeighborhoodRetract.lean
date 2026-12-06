/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Relabel.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Neighborhood
public import TauCeti.Topology.EuclideanNeighborhoodRetract
public import TauCeti.Topology.Triangulable.Basic
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Compact

/-!
# Finite polyhedra are Euclidean neighbourhood retracts

Let `K` be an abstract simplicial complex on a finite vertex type `ι`. This file shows that its
realization `|K|` is a Euclidean neighbourhood retract, a retract of an open subset of some `ℝⁿ`
(`AbstractSimplicialComplex.instIsEuclideanNeighborhoodRetractRealization`), and hence so is every
compact triangulable space (`TauCeti.IsTriangulable.isEuclideanNeighborhoodRetract`). Dold's
fixed-point index (`ContinuousMap.retractFixedPointIndex`, `ContinuousMap.globalFixedPointIndex`)
is therefore defined for the self-maps of every finite polyhedron and of every subcomplex of it,
such as its skeleta. These are the spaces of the simplicial proof of the Lefschetz–Hopf theorem,
which compares the fixed-point index of a self-map of a finite polyhedron with its Lefschetz
number through its simplicial approximations, their Hopf modifications
(`AbstractSimplicialComplex.hopfModification`) and the skeleta of the complex.

The proof has two steps.

* **The full simplex.** The realization of the full complex `⊤` on `ι`, whose faces are all the
  nonempty subsets of `ι`, is the standard simplex in `ℝ^ι`. It is a retract of the open set of
  points with a positive coordinate, by `r(y) v = (y v)⁺ / ∑_w (y w)⁺`.
* **Subcomplexes.** Inside the realization of `⊤`, the polyhedron of `K`, the points whose
  barycentric support is a face of `K`, is a retract of its open simplicial neighbourhood
  (`AbstractSimplicialComplex.openSimplicialNeighborhoodRetraction`), and it is homeomorphic to
  `|K|` (`PreAbstractSimplicialComplex.realizationRelabelingHomeomorph`). A retract of an open
  subset of a Euclidean neighbourhood retract is one
  (`TauCeti.IsEuclideanNeighborhoodRetract.of_retract`).

## Main results

* `AbstractSimplicialComplex.instIsEuclideanNeighborhoodRetractRealization`: the realization of a
  complex on a finite vertex type is a Euclidean neighbourhood retract.
* `TauCeti.IsTriangulable.isEuclideanNeighborhoodRetract`: a compact triangulable space is a
  Euclidean neighbourhood retract.

## References

* A. Dold, *Lectures on Algebraic Topology*, Springer, 1972, Chapter IV, §8 (Euclidean
  neighbourhood retracts).
* A. Hatcher, *Algebraic Topology*, Cambridge University Press 2002, Appendix (Euclidean
  neighborhood retracts).
-/

public section

noncomputable section

open TopologicalSpace TauCeti

namespace AbstractSimplicialComplex

variable {ι : Type*}

section Simplex

variable [Fintype ι]

/-- The sum `∑_w (y w)⁺` of the positive parts of the coordinates. -/
private def posSum (y : ι → ℝ) : ℝ :=
  ∑ w, max (y w) 0

private theorem continuous_posSum : Continuous (posSum (ι := ι)) :=
  continuous_finsetSum _ fun w _ ↦ (continuous_apply w).max continuous_const

private theorem posSum_realization (x : Realization (⊤ : AbstractSimplicialComplex ι)) :
    posSum x.val = 1 := by
  simp only [posSum, max_eq_left (Realization.nonneg _ x _)]
  exact Realization.sum_eq_one_of_support_subset _ x (Finset.subset_univ _)

/-- The renormalized positive parts of the coordinates form a point of the full simplex. -/
private theorem simplexCoord_mem {y : ι → ℝ} (hy : 0 < posSum y) :
    Finsupp.equivFunOnFinite.symm (fun v ↦ max (y v) 0 / posSum y) ∈
      (standardGeometricComplex (⊤ : AbstractSimplicialComplex ι)).space := by
  classical
  have hne : (Finset.univ : Finset ι).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [posSum, h] at hy
  refine mem_realization_iff.mpr
    ⟨Finset.univ, TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr hne, ?_⟩
  rw [Finset.coe_image]
  refine mem_standardSimplex_iff.mpr
    ⟨fun v ↦ ?_, ?_, fun v _ ↦ Finset.mem_coe.mpr (Finset.mem_univ v)⟩
  · rw [Finsupp.coe_equivFunOnFinite_symm]
    exact div_nonneg (le_max_right _ _) hy.le
  · rw [Finsupp.sum_fintype _ _ fun _ ↦ rfl]
    simp only [Finsupp.coe_equivFunOnFinite_symm, ← Finset.sum_div]
    exact div_self hy.ne'

/-- The full simplex on `ι` is a retract of the open set of points of `ℝ^ι` with a positive
coordinate, by `r(y) v = (y v)⁺ / ∑_w (y w)⁺`. -/
private def simplexNeighborhoodRetraction :
    NeighborhoodRetraction (Realization (⊤ : AbstractSimplicialComplex ι)) (ι → ℝ) where
  nhd := ⟨{y | 0 < posSum y}, isOpen_lt continuous_const continuous_posSum⟩
  incl := ⟨fun x ↦ ⟨x.val, show 0 < posSum x.val by rw [posSum_realization]; exact one_pos⟩,
    (continuous_realization_coe _).subtype_mk _⟩
  retract :=
    { toFun y := ⟨_, simplexCoord_mem y.property⟩
      continuous_toFun := by
        refine (isClosedEmbedding_realization_coe _
          (Set.toFinite _)).isEmbedding.continuous_iff.mpr (continuous_pi fun v ↦ ?_)
        simp only [Function.comp_apply, Finsupp.coe_equivFunOnFinite_symm]
        exact (((continuous_apply v).max continuous_const).comp continuous_subtypeVal).div
          (continuous_posSum.comp continuous_subtypeVal) fun y ↦ y.property.ne' }
  retract_incl x := by
    refine Subtype.ext (Finsupp.ext fun v ↦ ?_)
    -- By definition, the coordinates of `r(x)` are the renormalized positive parts of those of `x`.
    change max (x.val v) 0 / posSum x.val = x.val v
    rw [posSum_realization, div_one, max_eq_left (Realization.nonneg _ x v)]

end Simplex

/-- **Finite polyhedra are Euclidean neighbourhood retracts.** The realization of an abstract
simplicial complex on a finite vertex type is homeomorphic to a retract of an open subset of
some `ℝⁿ`. -/
instance instIsEuclideanNeighborhoodRetractRealization [Finite ι]
    (K : AbstractSimplicialComplex ι) : IsEuclideanNeighborhoodRetract (Realization K) := by
  classical
  have := Fintype.ofFinite ι
  let T : AbstractSimplicialComplex ι := ⊤
  let P := K.toPreAbstractSimplicialComplex
  have : IsEuclideanNeighborhoodRetract (Realization T) :=
    simplexNeighborhoodRetraction.isEuclideanNeighborhoodRetract
  -- The polyhedron of `K` in the full simplex is a retract of its open simplicial neighbourhood.
  let V : Opens (Realization T) := ⟨_, T.isOpen_openSimplicialNeighborhood P⟩
  have : IsEuclideanNeighborhoodRetract {y : Realization T // y.val.support ∈ P} :=
    IsEuclideanNeighborhoodRetract.of_retract (Y := V)
      (ContinuousMap.inclusion (T.setOf_support_mem_subset_openSimplicialNeighborhood P))
      (T.openSimplicialNeighborhoodRetraction P)
      (T.openSimplicialNeighborhoodRetraction_inclusion P)
  have hmap : P.map (Function.Embedding.refl ι) = P := by
    simpa only [Function.Embedding.coe_refl] using PreAbstractSimplicialComplex.map_id (K := P)
  exact IsEuclideanNeighborhoodRetract.of_homeomorph
    (P.realizationRelabelingHomeomorph (L := T) (Function.Embedding.refl ι) hmap rfl
      (PreAbstractSimplicialComplex.le_top P)).symm

end AbstractSimplicialComplex

namespace TauCeti

/-- **Compact triangulable spaces are Euclidean neighbourhood retracts.** A compact space
homeomorphic to the realization of an abstract simplicial complex is a Euclidean neighbourhood
retract: the complex has finitely many vertices, since its realization is compact. -/
theorem IsTriangulable.isEuclideanNeighborhoodRetract {X : Type*} [TopologicalSpace X]
    [CompactSpace X] (h : IsTriangulable X) : IsEuclideanNeighborhoodRetract X := by
  obtain ⟨ι, K, ⟨e⟩⟩ := (isTriangulable_iff X).mp h
  have := e.symm.compactSpace
  have : Finite ι := K.compactSpace_realization_iff_finite.mp inferInstance
  exact .of_homeomorph e

end TauCeti
