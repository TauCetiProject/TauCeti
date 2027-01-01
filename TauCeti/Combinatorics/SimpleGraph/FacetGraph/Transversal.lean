/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SetFamily.Transversal
public import TauCeti.Combinatorics.SimpleGraph.FacetGraph
public import TauCeti.Combinatorics.SimpleGraph.Hamming
import TauCeti.Combinatorics.SimpleGraph.Diam

/-!
# The facet graph of the boundary of a cross-polytope

Partition `ι × Q` into the blocks `{i} × Q`. The transversals of this partition, the sets that
meet every block in exactly one point, form the family `TauCeti.transversalFamily ι Q`. They are the
facets of the join of `|ι|` copies of the discrete complex on `Q`; for a two-element `Q` this join
is the boundary complex of the cross-polytope of dimension `|ι|`, with the two points of a block as
opposite vertices, and for `|ι| = 3` it is the boundary of the octahedron.

The transversals form a normal complex, and for `ι = Fin d` the facet graph is the Hamming graph
`H(d, |Q|)`. In particular the facet graph of the boundary of the `d`-dimensional cross-polytope
is the `d`-dimensional hypercube. Its diameter is `d = 2 * d - d`, the number of vertices minus the
rank, so the boundaries of cross-polytopes attain the Hirsch bound.

## Main definitions

* `TauCeti.hammingGraphIsoFacetGraph`: the isomorphism between the Hamming graph `H(d, |Q|)` and the
  facet graph of `transversalFamily (Fin d) Q`.

## Main statements

* `TauCeti.isNormalComplex_transversalFamily`: the transversals form a normal complex.
* `TauCeti.facetGraph_transversalFamily_diam`: for `Q` with at least two elements the facet graph
  of `transversalFamily (Fin d) Q` has diameter `d`.

## References

* F. Santos, *Recent progress on the combinatorial diameter of polytopes and simplicial
  complexes*, TOP 21 (2013), 426-460; arXiv:1307.5900v1. Definition 3.1 for normal complexes.
-/

public section

open Finset

namespace TauCeti

/-- **The transversals of the blocks `{i} × Q` form a normal complex.** For a two-element `Q` this
says that the boundary of a cross-polytope is normal. -/
theorem isNormalComplex_transversalFamily (ι Q : Type*) [Fintype ι] [DecidableEq ι] [Fintype Q]
    [DecidableEq Q] : (transversalFamily ι Q).IsNormalComplex := by
  refine isNormalComplex_of_exists_exchange fun X hX Y hY hXY ↦ ?_
  obtain ⟨f, rfl⟩ := mem_transversalFamily.1 hX
  obtain ⟨g, rfl⟩ := mem_transversalFamily.1 hY
  obtain ⟨i, hi⟩ : ∃ i, f i ≠ g i := Function.ne_iff.1 fun h ↦ hXY (by rw [h])
  refine ⟨(i, f i), by simp [hi.symm], (i, g i), by simp [hi],
    mem_transversalFamily.2 ⟨Function.update f i (g i), ?_⟩⟩
  ext ⟨j, q⟩
  obtain rfl | hj := eq_or_ne j i
  · simp only [mem_insert, mem_erase, Function.mem_finsetGraph, Function.update_self,
      Prod.mk.injEq, true_and]
    grind
  · simp [hj]

/-- **The facet graph of the family of transversals is the Hamming graph**: sending a word to its
graph is an isomorphism from `H(d, |Q|)`. For `Q = Bool` the facet graph of the boundary of the
`d`-dimensional cross-polytope is the hypercube. -/
noncomputable def hammingGraphIsoFacetGraph (d : ℕ) (Q : Type*) [Fintype Q] [DecidableEq Q] :
    SimpleGraph.hammingGraph d Q ≃g (transversalFamily (Fin d) Q).facetGraph where
  toEquiv := transversalFamilyEquiv (Fin d) Q
  map_rel_iff' {f g} := by
    rw [facetGraph_adj, coe_transversalFamilyEquiv_apply, coe_transversalFamilyEquiv_apply,
      Function.card_finsetGraph_sdiff, Function.card_finsetGraph_sdiff, hammingDist_comm g f,
      and_self, SimpleGraph.hammingGraph_adj]

/-- The isomorphism from the Hamming graph sends a word to its graph. -/
@[simp]
theorem hammingGraphIsoFacetGraph_apply {d : ℕ} {Q : Type*} [Fintype Q] [DecidableEq Q]
    (f : Fin d → Q) : hammingGraphIsoFacetGraph d Q f = transversalFamilyEquiv (Fin d) Q f :=
  (rfl)

/-- For `Q` with at least two elements, the facet graph of the transversals of `d` copies of `Q` has
diameter `d`. For `Q = Bool` this is the number `2 * d` of vertices of the cross-polytope minus
the rank `d` of its boundary complex. -/
@[simp]
theorem facetGraph_transversalFamily_diam (d : ℕ) (Q : Type*) [Fintype Q] [DecidableEq Q]
    [Nontrivial Q] :
    (transversalFamily (Fin d) Q).facetGraph.diam = d :=
  (hammingGraphIsoFacetGraph d Q).diam_eq.trans SimpleGraph.hammingGraph_diam

end TauCeti
