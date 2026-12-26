/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Skeleton
public import TauCeti.Topology.CWComplex.Classical.Map

/-!
# Simplicial realizations are cellular

The CW filtration of a weak simplicial realization agrees with its simplicial filtration:
`skeletonLT n` consists of points with at most `n` nonzero barycentric coordinates, and the
ordinary `n`-skeleton is the image of the realization of the simplicial `n`-skeleton.
Consequently every simplicial map induces a cellular map, including maps that identify vertices
and collapse dimensions. This supplies the cellularity hypothesis needed to apply cellular
chains to simplicial realizations.

Likewise the polyhedron of a family of faces closed under passing to nonempty subsets is a CW
subcomplex of the realization (`AbstractSimplicialComplex.realizationSubcomplex`).

The CW structures are the existing `AbstractSimplicialComplex.realizationCWComplex` structures.
The induced map is the existing `SimplicialMap.realizationMap`, restricted to the universal
subsets as required by `TauCeti.IsCellular`; no second realization map is introduced.

## References

* A. Hatcher, *Algebraic Topology*, Chapter 0 and Section 2.2 (simplicial CW structures
  and cellular maps).
-/

public noncomputable section

open Set Topology

namespace AbstractSimplicialComplex

variable {ι : Type*} [LinearOrder ι] (K : AbstractSimplicialComplex ι)

/-- The ordinary CW `n`-skeleton is the realized simplicial `n`-skeleton, with its existing
subspace inclusion into the weak realization. -/
theorem skeleton_realizationCWComplex (n : ℕ) :
    letI := realizationCWComplex K
    (RelCWComplex.skeleton (univ : Set (Realization K)) n : Set (Realization K)) =
      range (realizationMap (K.skeleton_le n)) := by
  rw [RelCWComplex.skeleton, ← Nat.cast_one, ← Nat.cast_add]
  simp only [skeletonLT_realizationCWComplex, ENat.natCast_le_natCast,
    range_realizationMap_skeleton]

/-- **The polyhedron of a subcomplex is a CW subcomplex.** For a family `P` of nonempty finite
vertex sets, closed under passing to nonempty subsets, the points of `|K|` whose barycentric support
is a face of `P` form a subcomplex of the CW complex `|K|`. Its cells are the faces of `K` that are
faces of `P`. -/
def realizationSubcomplex (P : PreAbstractSimplicialComplex ι) :
    letI := realizationCWComplex K
    RelCWComplex.Subcomplex (univ : Set (Realization K)) :=
  letI := realizationCWComplex K
  { carrier := {x | x.val.support ∈ P}
    I n := {c | (realizationCellEquiv K n c).val.val ∈ P}
    closed' := K.isClosed_setOf_support_mem P
    union' := by
      ext x
      simp only [empty_union, mem_iUnion, mem_ofPred_eq]
      constructor
      · rintro ⟨n, ⟨c, hc⟩, hx⟩
        obtain ⟨c, rfl⟩ := (realizationCellEquiv K n).symm.surjective c
        rw [openCell_realizationCellEquiv_symm] at hx
        rw [mem_ofPred_eq, Equiv.apply_symm_apply] at hc
        exact hx.symm ▸ hc
      · intro hx
        have hcard : x.val.support.card = x.val.support.card - 1 + 1 := (Nat.sub_add_cancel
          (Finset.card_pos.mpr (K.isRelLowerSet_faces.prop_of_mem (support_mem K x)))).symm
        let c : RealizationCell K (x.val.support.card - 1) := ⟨⟨_, support_mem K x⟩, hcard⟩
        refine ⟨_, ⟨(realizationCellEquiv K _).symm c, by simpa [c] using hx⟩, ?_⟩
        rw [openCell_realizationCellEquiv_symm]
        exact rfl }

/-- A point lies in the CW subcomplex of `P` exactly when its barycentric support is a face of
`P`. -/
@[simp]
theorem mem_realizationSubcomplex {P : PreAbstractSimplicialComplex ι} {x : Realization K} :
    letI := realizationCWComplex K
    x ∈ realizationSubcomplex K P ↔ x.val.support ∈ P :=
  Iff.rfl

end AbstractSimplicialComplex

namespace PreAbstractSimplicialComplex.SimplicialMap

open AbstractSimplicialComplex

section Filtration

variable {ι κ : Type*} [LinearOrder ι] [LinearOrder κ]
  {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ}

/-- A simplicial realization preserves every stage of the classical CW filtration.
No injectivity assumption on the vertex map is needed. -/
theorem mapsTo_realizationMap_skeletonLT
    (f : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (n : ℕ∞) :
    letI := realizationCWComplex K
    letI := realizationCWComplex L
    MapsTo f.realizationMap
      (RelCWComplex.skeletonLT (univ : Set (Realization K)) n)
      (RelCWComplex.skeletonLT (univ : Set (Realization L)) n) := by
  simp only [skeletonLT_realizationCWComplex]
  intro x hx
  exact (ENat.natCast_le_natCast.mpr (f.card_support_realizationMap_le x)).trans hx

end Filtration

universe u

variable {ι κ : Type u} [LinearOrder ι] [LinearOrder κ]
  {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ}

/-- Every simplicial map induces a cellular map for the canonical simplicial CW structures.
The universal-subset restriction is the map used by the cellular-chain functor. The common
universe is required by the existing `TauCeti.IsCellular` interface. -/
theorem isCellular_realizationMap
    (f : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex) :
    letI := realizationCWComplex K
    letI := realizationCWComplex L
    TauCeti.IsCellular (univ : Set (Realization K)) (univ : Set (Realization L))
      (TopCat.ofHom (f.realizationMap.restrictPreimage univ)) := by
  intro n x hx
  exact f.mapsTo_realizationMap_skeletonLT n hx

end PreAbstractSimplicialComplex.SimplicialMap
