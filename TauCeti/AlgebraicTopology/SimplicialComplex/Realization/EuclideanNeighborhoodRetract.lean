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
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Compact
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Restriction
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Skeleton
import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.Realization
import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Iterated.Basic
import TauCeti.Analysis.Convex.StdSimplex.Boundary
import TauCeti.Analysis.Convex.StdSimplex.ProbabilitySimplex
import TauCeti.Probability.Distributions.LogisticNormal.Chart

/-!
# Finite polyhedra and Euclidean neighbourhood retracts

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

Conversely, every compact Euclidean neighbourhood retract is a retract of a finite polyhedron
(`TauCeti.IsEuclideanNeighborhoodRetract.exists_realization_retract`), so the compact Euclidean
neighbourhood retracts are exactly the retracts of finite polyhedra. This is how theorems proved for
finite polyhedra by simplicial approximation, such as the Lefschetz fixed point theorem, reach
compact Euclidean neighbourhood retracts, among them all compact smooth manifolds.

* **Polyhedral neighbourhoods.** If `C ⊆ O` are a closed and an open subset of a finite
  polyhedron `|K|`, some finite polyhedron lies between them
  (`AbstractSimplicialComplex.exists_isClosedEmbedding_subset_range_subset`): after enough
  barycentric subdivisions every open vertex star lies in `O` or misses `C`, and the vertices
  whose open stars lie in `O` span it.
* **Retracts.** If a compact space `X` is a retract of an open subset of `|K|`, it is therefore a
  retract of a polyhedral neighbourhood of its image
  (`TauCeti.NeighborhoodRetraction.exists_realization_retract`). A retract of an open subset of
  `ℝⁿ` is one of an open subset of the standard `n`-simplex, since the logistic chart
  `x ↦ (1 : eˣ¹ : ⋯ : eˣⁿ)` (`TauCeti.Probability.logisticNormalChartHomeomorph`) is a
  homeomorphism of `ℝⁿ` onto the open simplex.

## Main results

* `AbstractSimplicialComplex.instIsEuclideanNeighborhoodRetractRealization`: the realization of a
  complex on a finite vertex type is a Euclidean neighbourhood retract.
* `AbstractSimplicialComplex.isEuclideanNeighborhoodRetract_setOf_card_support_le`: so are its
  skeleta, as subspaces of the realization.
* `TauCeti.IsTriangulable.isEuclideanNeighborhoodRetract`: a compact triangulable space is a
  Euclidean neighbourhood retract.
* `AbstractSimplicialComplex.exists_isClosedEmbedding_subset_range_subset`: a finite polyhedron
  between a closed subset of a finite polyhedron and an open neighbourhood of it.
* `TauCeti.NeighborhoodRetraction.exists_realization_retract`: a compact retract of an open subset
  of a finite polyhedron is a retract of a finite polyhedron.
* `TauCeti.IsEuclideanNeighborhoodRetract.exists_realization_retract`: a compact Euclidean
  neighbourhood retract is a retract of a finite polyhedron.

## References

* A. Dold, *Lectures on Algebraic Topology*, Springer, 1972, Chapter IV, §8 (Euclidean
  neighbourhood retracts).
* A. Hatcher, *Algebraic Topology*, Cambridge University Press 2002, Appendix (Euclidean
  neighborhood retracts), Corollary A.8 (compact Euclidean neighbourhood retracts are the retracts
  of finite simplicial complexes).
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

/-! ### Compact Euclidean neighbourhood retracts are retracts of finite polyhedra -/

open Topology TauCeti.SetLike

namespace AbstractSimplicialComplex

universe u

variable {ι : Type u}

/-- **Polyhedral neighbourhoods.** Let `K` be a complex with finitely many faces, and let `C ⊆ O`
be a closed and an open subset of its realization. Then some finite polyhedron sits between them:
there is a complex `L` with finitely many faces and a closed embedding `f : |L| → |K|` with
`C ⊆ f(|L|) ⊆ O`. -/
theorem exists_isClosedEmbedding_subset_range_subset {K : AbstractSimplicialComplex ι}
    (hfin : K.faces.Finite) {C O : Set (Realization K)} (hC : IsClosed C) (hO : IsOpen O)
    (hCO : C ⊆ O) :
    ∃ (κ : Type u) (L : AbstractSimplicialComplex κ) (f : C(Realization L, Realization K)),
      L.faces.Finite ∧ IsClosedEmbedding f ∧ C ⊆ Set.range f ∧ Set.range f ⊆ O := by
  classical
  -- After `s` subdivisions, the image of every open vertex star lies in `O` or misses `C`.
  obtain ⟨s, hs⟩ := (eventually_forall_exists_image_openStarRealization_subset hfin
    (U := fun b : Bool ↦ cond b O Cᶜ) (fun b ↦ by cases b; exacts [hC.isOpen_compl, hO])
    (Set.eq_univ_of_forall fun y ↦ Set.mem_iUnion.2 <| by
      by_cases hy : y ∈ C
      exacts [⟨true, hCO hy⟩, ⟨false, hy⟩])).exists
  set K' := (K.iteratedBarycentricSubdivision s).2
  set b := K.iteratedBarycentricSubdivisionRealizationHomeomorph s
  -- The required subcomplex is spanned by the vertices whose open stars land in `O`.
  set S : Set (K.iteratedBarycentricSubdivision s).1 := {w | b '' K'.openStarRealization w ⊆ O}
  have : Finite (Face K') := (finite_faces_iteratedBarycentricSubdivision K hfin s).to_subtype
  have : Finite (K.iteratedBarycentricSubdivision s).1 :=
    Finite.of_injective (fun w ↦ (⟨{w}, K'.singleton_mem w⟩ : Face K')) fun _ _ h ↦
      Finset.singleton_injective (congrArg Subtype.val h)
  have := Fintype.ofFinite S
  have hmem (y : Realization K') {w} (hw : w ∈ y.val.support) :
      b y ∈ b '' K'.openStarRealization w :=
    ⟨y, (mem_openStarRealization _).2 (Realization.pos_of_mem_support _ y hw), rfl⟩
  refine ⟨S, K'.restrict S, b.toContinuousMap.comp
    ⟨_, (K'.isClosedEmbedding_restrictInclusion_realizationMap S).continuous⟩, Set.toFinite _,
    b.isClosedEmbedding.comp (K'.isClosedEmbedding_restrictInclusion_realizationMap S), ?_, ?_⟩
  · -- A point of `C` is carried by vertices whose open stars meet `C`, hence lie in `O`.
    intro c hc
    obtain ⟨y, rfl⟩ := b.surjective c
    obtain ⟨z, rfl⟩ := (K'.mem_range_restrictInclusion_realizationMap S y).2 fun w hw ↦ by
      obtain ⟨_ | _, hi⟩ := hs w
      exacts [absurd hc (hi (hmem y hw)), hi]
    exact ⟨z, rfl⟩
  · -- A point of `|L|` lies in the open star of a vertex of `S`.
    rintro _ ⟨z, rfl⟩
    have hy := (K'.mem_range_restrictInclusion_realizationMap S _).1 ⟨z, rfl⟩
    obtain ⟨w, hw⟩ := K'.isRelLowerSet_faces.prop_of_mem
      (support_mem K' ((K'.restrictInclusion S).realizationMap z))
    exact hy hw (hmem _ hw)

end AbstractSimplicialComplex

open AbstractSimplicialComplex

namespace TauCeti

universe u

namespace NeighborhoodRetraction

variable {ι : Type u} {X : Type*} [TopologicalSpace X]

/-- **A compact retract of an open subset of a finite polyhedron is a retract of a finite
polyhedron.** If a compact space `X` is a retract of an open subset of the realization of a complex
with finitely many faces, then there are a complex `L` with finitely many faces and maps
`i : X → |L|` and `r : |L| → X` with `r ∘ i = id`. -/
theorem exists_realization_retract [CompactSpace X] {K : AbstractSimplicialComplex ι}
    (hfin : K.faces.Finite) (ρ : NeighborhoodRetraction X (Realization K)) :
    ∃ (κ : Type u) (L : AbstractSimplicialComplex κ), L.faces.Finite ∧
      ∃ (i : C(X, Realization L)) (r : C(Realization L, X)), r.comp i = ContinuousMap.id X := by
  have hincl : Continuous fun x ↦ (ρ.incl x : Realization K) :=
    continuous_subtypeVal.comp ρ.incl.continuous
  obtain ⟨κ, L, f, hL, hf, hCf, hfO⟩ := exists_isClosedEmbedding_subset_range_subset hfin
    (isCompact_range hincl).isClosed ρ.nhd.isOpen
    (Set.range_subset_iff.2 fun x ↦ (ρ.incl x).property)
  let e := hf.isEmbedding.toHomeomorph
  refine ⟨κ, L, hL, ⟨fun x ↦ e.symm ⟨ρ.incl x, hCf ⟨x, rfl⟩⟩,
    e.symm.continuous.comp (hincl.subtype_mk _)⟩,
    ⟨fun z ↦ ρ.retract ⟨f z, hfO ⟨z, rfl⟩⟩, ρ.retract.continuous.comp (f.continuous.subtype_mk _)⟩,
    ContinuousMap.ext fun x ↦ ?_⟩
  have he : f (e.symm ⟨ρ.incl x, hCf ⟨x, rfl⟩⟩) = ρ.incl x :=
    congrArg Subtype.val (e.apply_symm_apply ⟨ρ.incl x, hCf ⟨x, rfl⟩⟩)
  exact (congrArg ρ.retract (Subtype.ext he)).trans (ρ.retract_incl x)

end NeighborhoodRetraction

section LogisticChart

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open Convexity Probability

/-- A neighbourhood retraction into `ℝ^{ι ∖ {r}}` gives one into the standard simplex on `ι`,
through the logistic chart `TauCeti.Probability.logisticNormalChartHomeomorph r`, a homeomorphism
onto the open simplex, which is open in the standard simplex. -/
private def stdSimplexRetraction {X : Type*} [TopologicalSpace X] (r : ι)
    (ρ : NeighborhoodRetraction X (EuclideanSpace ℝ {i // i ≠ r})) :
    NeighborhoodRetraction X (StdSimplex ℝ ι) :=
  -- The logistic chart, as a homeomorphism onto the open simplex inside `StdSimplex ℝ ι`.
  let e : EuclideanSpace ℝ {i // i ≠ r} ≃ₜ
      (fun t : StdSimplex ℝ ι ↦ ⇑t.weights) ⁻¹' openStdSimplex ℝ ι :=
    (logisticNormalChartHomeomorph r).trans <|
      ((EuclideanSpace.equiv ι ℝ).toHomeomorph.subtype fun _ ↦ by simp).trans
        ((StdSimplex.isEmbedding_toFun_comp_weights ℝ ι).homeomorphOfSubsetRange
          openStdSimplex_subset).symm
  have hj : IsOpenEmbedding (Subtype.val ∘ e) :=
    isOpen_preimage_openStdSimplex.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding
  let f := hj.isEmbedding.homeomorphImage ρ.nhd
  { nhd := ⟨_, hj.isOpenMap _ ρ.nhd.isOpen⟩
    incl := f.toContinuousMap.comp ρ.incl
    retract := ρ.retract.comp f.symm.toContinuousMap
    retract_incl x := by simp }

end LogisticChart

/-- **Compact Euclidean neighbourhood retracts are retracts of finite polyhedra.** A compact
Euclidean neighbourhood retract `X` admits, for a complex `L` with finitely many faces, maps
`i : X → |L|` and `r : |L| → X` with `r ∘ i = id`. The vertex type of `L` may be taken in any
universe. Together with `AbstractSimplicialComplex.instIsEuclideanNeighborhoodRetractRealization`,
this characterizes the compact Euclidean neighbourhood retracts as the retracts of finite
polyhedra. -/
theorem IsEuclideanNeighborhoodRetract.exists_realization_retract (X : Type*) [TopologicalSpace X]
    [CompactSpace X] [IsEuclideanNeighborhoodRetract X] :
    ∃ (κ : Type u) (L : AbstractSimplicialComplex κ), L.faces.Finite ∧
      ∃ (i : C(X, Realization L)) (r : C(Realization L, X)), r.comp i = ContinuousMap.id X := by
  obtain ⟨n, ⟨ρ⟩⟩ := IsEuclideanNeighborhoodRetract.exists_neighborhoodRetraction (X := X)
  -- Relabel the coordinates of `ℝⁿ` by the vertices other than `none` of `Option (ULift (Fin n))`.
  let e : EuclideanSpace ℝ (Fin n) ≃ₜ
      EuclideanSpace ℝ {i : Option (ULift.{u} (Fin n)) // i ≠ none} :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
      (Equiv.ulift.symm.trans (Equiv.removeNone (Equiv.optionSubtypeNe none)).symm)).toHomeomorph
  exact NeighborhoodRetraction.exists_realization_retract
    (K := (⊤ : AbstractSimplicialComplex (Option (ULift.{u} (Fin n))))) (Set.toFinite _)
    ((stdSimplexRetraction none (ρ.transHomeomorph e)).transHomeomorph
      realizationTopHomeomorphStdSimplex.symm)

end TauCeti
