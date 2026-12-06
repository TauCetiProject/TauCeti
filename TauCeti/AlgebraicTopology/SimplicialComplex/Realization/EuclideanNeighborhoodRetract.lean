/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Relabel.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Neighborhood
public import TauCeti.Topology.EuclideanNeighborhoodRetract
public import TauCeti.Topology.Triangulable.Basic
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Compact
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Skeleton
import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.Realization
import TauCeti.Analysis.Convex.StdSimplex.ProbabilitySimplex

/-!
# Finite polyhedra are Euclidean neighbourhood retracts

Let `K` be an abstract simplicial complex on a finite vertex type `ι`. This file shows that its
realization `|K|` is a Euclidean neighbourhood retract, a retract of an open subset of some `ℝⁿ`
(`AbstractSimplicialComplex.instIsEuclideanNeighborhoodRetractRealization`), and hence so is every
compact triangulable space (`TauCeti.IsTriangulable.isEuclideanNeighborhoodRetract`). Dold's
fixed-point index (`ContinuousMap.retractFixedPointIndex`, `ContinuousMap.globalFixedPointIndex`)
is therefore defined for the self-maps of every finite polyhedron and of every subcomplex of it,
such as its skeleta; read as the subspaces of points of `|K|` with at most `n + 1` nonzero
coordinates, the skeleta are Euclidean neighbourhood retracts as well
(`AbstractSimplicialComplex.isEuclideanNeighborhoodRetract_setOf_card_support_le`).
These are the spaces of the simplicial proof of the Lefschetz–Hopf theorem,
which compares the fixed-point index of a self-map of a finite polyhedron with its Lefschetz
number through its simplicial approximations, their Hopf modifications
(`AbstractSimplicialComplex.hopfModification`) and the skeleta of the complex.

The proof has two steps.

* **The full simplex.** The realization of the full complex `⊤` on `ι`, whose faces are all the
  nonempty subsets of `ι`, is the standard simplex in `ℝ^ι`
  (`AbstractSimplicialComplex.realizationTopHomeomorphStdSimplex`). It is a retract of the open
  set of points with a positive coordinate, by normalizing the positive parts of the coordinates,
  `r(y) v = (y v)⁺ / ∑_w (y w)⁺` (`TauCeti.normalizeWeights`).
* **Subcomplexes.** Inside the realization of `⊤`, the polyhedron of `K`, the points whose
  barycentric support is a face of `K`, is a retract of its open simplicial neighbourhood
  (`AbstractSimplicialComplex.openSimplicialNeighborhoodRetraction`), and it is homeomorphic to
  `|K|` (`PreAbstractSimplicialComplex.realizationRelabelingHomeomorph`). A retract of an open
  subset of a Euclidean neighbourhood retract is one
  (`TauCeti.IsEuclideanNeighborhoodRetract.of_retract`).

## Main results

* `AbstractSimplicialComplex.instIsEuclideanNeighborhoodRetractRealization`: the realization of a
  complex on a finite vertex type is a Euclidean neighbourhood retract.
* `AbstractSimplicialComplex.isEuclideanNeighborhoodRetract_setOf_card_support_le`: so are its
  skeleta, as subspaces of the realization.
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

open Convexity

/-- The renormalized positive parts `(y v)⁺ / ∑_w (y w)⁺` of the coordinates of a point of
`ℝ^ι` with a positive coordinate, as a point of the standard simplex. -/
private def posPartSimplex (y : ι → ℝ) (hy : 0 < ∑ v, max (y v) 0) : StdSimplex ℝ ι where
  weights := Finsupp.equivFunOnFinite.symm (normalizeWeights fun v ↦ max (y v) 0)
  nonneg v := by
    rw [Finsupp.coe_equivFunOnFinite_symm, normalizeWeights_apply]
    exact div_nonneg (le_max_right _ _) hy.le
  total := by
    rw [Finsupp.sum_fintype _ _ fun _ ↦ rfl]
    simpa only [Finsupp.coe_equivFunOnFinite_symm] using sum_normalizeWeights hy.ne'

private theorem posPartSimplex_weights (y : ι → ℝ) (hy : 0 < ∑ v, max (y v) 0) :
    ⇑(posPartSimplex y hy).weights = normalizeWeights fun v ↦ max (y v) 0 :=
  Finsupp.coe_equivFunOnFinite_symm _

omit [Fintype ι] in
/-- The weights of a point of the standard simplex are their own positive parts. -/
private theorem posPart_weights (t : StdSimplex ℝ ι) :
    (fun v ↦ max (t.weights v) 0) = ⇑t.weights :=
  funext fun v ↦ max_eq_left (t.weights_nonneg v)

/-- The standard simplex on `ι` is a retract of the open set of points of `ℝ^ι` with a positive
coordinate, by `r(y) v = (y v)⁺ / ∑_w (y w)⁺`. -/
private def simplexNeighborhoodRetraction : NeighborhoodRetraction (StdSimplex ℝ ι) (ι → ℝ) where
  nhd := ⟨{y | 0 < ∑ v, max (y v) 0}, isOpen_lt continuous_const
    (continuous_finsetSum _ fun v _ ↦ (continuous_apply v).max continuous_const)⟩
  incl := ⟨fun t ↦ ⟨t.weights,
      lt_of_lt_of_eq one_pos (by rw [posPart_weights, t.total_of_fintype])⟩,
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ ι).continuous.subtype_mk _⟩
  retract :=
    { toFun y := posPartSimplex y.val y.property
      continuous_toFun := by
        refine (StdSimplex.isEmbedding_toFun_comp_weights ℝ ι).continuous_iff.mpr
          (continuous_iff_continuousAt.mpr fun y ↦ ?_)
        simp only [Function.comp_def, posPartSimplex_weights]
        exact ((continuousAt_normalizeWeights y.property.ne').comp
          (continuous_pi fun v ↦ (continuous_apply v).max continuous_const).continuousAt).comp
            continuous_subtypeVal.continuousAt }
  retract_incl t := by
    refine StdSimplex.ext (Finsupp.ext fun v ↦ ?_)
    simp only [ContinuousMap.coe_mk, posPartSimplex_weights, posPart_weights,
      normalizeWeights_apply, StdSimplex.total_of_fintype, div_one]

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
  have : IsEuclideanNeighborhoodRetract (Realization T) := by
    cases isEmpty_or_nonempty ι
    · have : IsEmpty (Realization T) :=
        ⟨fun x ↦ by simpa [Subsingleton.elim x.val 0] using Realization.sum_eq_one T x⟩
      exact .of_isEmpty
    · have := simplexNeighborhoodRetraction (ι := ι) |>.isEuclideanNeighborhoodRetract
      exact .of_homeomorph realizationTopHomeomorphStdSimplex.symm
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

/-- **The skeleta of a finite polyhedron are Euclidean neighbourhood retracts.** For a complex on a
finite vertex type, the `n`-skeleton of `|K|`, the closed subspace of points with at most `n + 1`
nonzero barycentric coordinates, is homeomorphic to the realization of the `n`-skeleton of `K`. -/
theorem isEuclideanNeighborhoodRetract_setOf_card_support_le [Finite ι]
    (K : AbstractSimplicialComplex ι) (n : ℕ) :
    IsEuclideanNeighborhoodRetract {x : Realization K | x.val.support.card ≤ n + 1} :=
  .of_homeomorph <| (isClosedEmbedding_realizationMap (K.skeleton_le n)).isEmbedding.toHomeomorph
    |>.trans (Homeomorph.setCongr (K.range_realizationMap_skeleton n))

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
