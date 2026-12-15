/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Twisted.LocallyFinite.Complement
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Iterated.Neighborhood
import TauCeti.AlgebraicTopology.Singular.Twisted.HomotopyInvariance.Relative

/-!
# Borel–Moore homology of the complement of a subcomplex

Let `K` be an abstract simplicial complex with finitely many faces, let `P` be a precomplex (for
instance a subcomplex of `K`), and let `|P| = {y | y.support ∈ P}` be its polyhedron in the
realization `|K|`. For every local coefficient system `L` on `|K|`, the Borel–Moore homology of the
complement `|K| \ |P|`, with coefficients in the restriction of `L`, is the relative homology of
the pair `(|K|, |P|)` (`TauCeti.LocalCoefficientSystem.borelMooreHomologyComplSubcomplexEquiv`):
`H^{BM}_j(|K| \ |P|; L) ≃ H_j(|K|, |P|; L)`.

The proof uses the regular neighbourhoods of `|P|`. The open simplicial neighbourhoods of `|P|` in
the iterated barycentric subdivisions of `K` strong deformation retract onto `|P|`
(`AbstractSimplicialComplex.exists_deformation_iteratedOpenSimplicialNeighborhood`), so their
relative homology modulo `|P|` vanishes, and they are cofinal among the neighbourhoods of `|P|`
(`AbstractSimplicialComplex.exists_iteratedOpenSimplicialNeighborhood_subset`). The comparison for
closed sets with such cofinal neighbourhoods in a compact regular space,
`TauCeti.LocalCoefficientSystem.borelMooreHomologyComplEquivOfNhds`, then applies.

For example, for the interval `K` with vertices `0, 1` and the subcomplex `P` of its two
vertices, this gives `H₁^{BM}((0, 1)) ≃ H₁([0, 1], {0, 1})`, while the ordinary homology
`H₁((0, 1))` vanishes.

## Main declarations

* `TauCeti.LocalCoefficientSystem.borelMooreHomologyComplSubcomplexEquiv`: the isomorphism
  `H^{BM}_j(|K| \ |P|; L) ≃ H_j(|K|, |P|; L)`.
* `LocalCoefficientSystem.twistedHomologyTotalToOuter_borelMooreHomologyComplSubcomplexEquiv`: its
  characterization through the relative classes of locally finite chains and excision.

## References

* C. P. Rourke, B. J. Sanderson, *Introduction to Piecewise-Linear Topology*, Springer (1972),
  Chapter 3 (derived neighbourhoods).
* G. E. Bredon, *Sheaf Theory*, 2nd ed., Graduate Texts in Mathematics 170, Chapter V.
-/

public section

noncomputable section

open CategoryTheory Limits Topology TauCeti.SetLike
open AbstractSimplicialComplex (Realization)

universe u v w

namespace TauCeti.LocalCoefficientSystem

variable {R : Type u} [Ring R] {ι : Type v} {K : AbstractSimplicialComplex ι}
  (P : PreAbstractSimplicialComplex ι)
  (L : LocalCoefficientSystem.{u, v, max v w} R (TopCat.of (Realization K)))

/-- The polyhedron of any precomplex is closed in the realization of `K`: it is the polyhedron of
the faces it shares with `K`. -/
private lemma isClosed_polyhedron :
    IsClosed {y : Realization K | y.val.support ∈ P} := by
  have h : {y : Realization K | y.val.support ∈ P} =
      {y : Realization K | y.val.support ∈ P ⊓ K.toPreAbstractSimplicialComplex} :=
    Set.ext fun y ↦ (and_iff_left (AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex.2
      (AbstractSimplicialComplex.support_mem K y))).symm
  rw [h]
  exact AbstractSimplicialComplex.isClosed_setOf_support_mem fun _ hσ ↦ hσ.2

/-- The relative homology of an iterated open simplicial neighbourhood of the polyhedron of `P`
modulo that polyhedron vanishes. -/
private lemma isZero_twistedHomology_iteratedOpenSimplicialNeighborhood (m k : ℕ) :
    IsZero ((TopPair.ofInclusion (X := TopCat.of (Realization K))
      (K.setOf_support_mem_subset_iteratedOpenSimplicialNeighborhood P m)).twistedHomology
      ((TopPair.ofSubset (X := TopCat.of (Realization K))
        (K.iteratedOpenSimplicialNeighborhood P m)).subspaceSystem L) k) := by
  obtain ⟨r, -, ⟨G⟩⟩ := K.exists_deformation_iteratedOpenSimplicialNeighborhood P m
  exact TopPair.isZero_twistedHomology_ofInclusion_of_homotopyRel _ r G _ k

variable (hfin : K.faces.Finite)

/-- **Borel–Moore homology of the complement of a subcomplex.** For a simplicial complex `K` with
finitely many faces, a precomplex `P` with polyhedron `|P|` in the realization `|K|`, and a local
coefficient system `L` on `|K|`, the Borel–Moore homology of `|K| \ |P|`, with coefficients in the
restriction of `L`, is the relative homology of `(|K|, |P|)`:
`H^{BM}_j(|K| \ |P|; L) ≃ H_j(|K|, |P|; L)`. -/
def borelMooreHomologyComplSubcomplexEquiv (j : ℕ) :
    borelMooreHomology ((pullback
        (X := TopCat.of ↥({y | y.val.support ∈ P}ᶜ : Set (TopCat.of (Realization K))))
        ⟨Subtype.val, continuous_subtypeVal⟩).obj L) j ≃ₗ[R]
      (TopPair.ofSubset (X := TopCat.of (Realization K))
        {y : Realization K | y.val.support ∈ P}).twistedHomology L j :=
  haveI := K.compactSpace_realization_of_finite_faces hfin
  borelMooreHomologyComplEquivOfNhds L (isClosed_polyhedron P)
    (K.isOpen_iteratedOpenSimplicialNeighborhood P)
    (K.setOf_support_mem_subset_iteratedOpenSimplicialNeighborhood P)
    (fun _ hW hPW ↦ K.exists_iteratedOpenSimplicialNeighborhood_subset P hfin hW hPW)
    (isZero_twistedHomology_iteratedOpenSimplicialNeighborhood P L) j

/-- The isomorphism `H^{BM}_j(|K| \ |P|; L) ≃ H_j(|K|, |P|; L)` followed by the quotient to
`H_j(|K|, |K| \ C; L)`, for any compact set `C` disjoint from `|P|`, sends a class to the relative
class of its locally finite representatives in `H_j(|K| \ |P|, |K| \ (|P| ∪ C); L)`, followed by
excision. Taking for `C` the complement of an iterated open simplicial neighbourhood of `|P|`, the
quotient is an isomorphism, so this determines the isomorphism. -/
theorem twistedHomologyTotalToOuter_borelMooreHomologyComplSubcomplexEquiv (j : ℕ)
    {C : Set (Realization K)} (hC : IsCompact C)
    (hCP : {y : Realization K | y.val.support ∈ P} ⊆ Cᶜ)
    (x : borelMooreHomology ((pullback
        (X := TopCat.of ↥({y | y.val.support ∈ P}ᶜ : Set (TopCat.of (Realization K))))
        ⟨Subtype.val, continuous_subtypeVal⟩).obj L) j) :
    ((TopTriple.ofSubset (X := TopCat.of (Realization K)) hCP).twistedHomologyTotalToOuter L
        j).hom (borelMooreHomologyComplSubcomplexEquiv P L hfin j x) =
      (TopPair.twistedHomologyMap (TopPair.excisionMap (X := TopCat.of (Realization K))
        {y : Realization K | y.val.support ∈ P}ᶜ Cᶜ) L j).hom
        ((HomologicalComplex.homologyMap (TopPair.locallyFiniteChainComplexToRelative
          (TopPair.ofSubset (X := TopCat.of ↥{y : Realization K | y.val.support ∈ P}ᶜ)
            (Subtype.val ⁻¹' C)ᶜ) _
          (IsInducing.subtypeVal.isCompact_preimage' hC
            ((Set.subset_compl_comm.1 hCP).trans_eq Subtype.range_coe.symm)
            ).compl_range_ofSubset_compl_map) j).hom x) :=
  haveI := K.compactSpace_realization_of_finite_faces hfin
  twistedHomologyTotalToOuter_borelMooreHomologyComplEquivOfNhds L _ _ _ _ _ j hC hCP x

end TauCeti.LocalCoefficientSystem
