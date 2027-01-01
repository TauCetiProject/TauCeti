/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.FacetGraph
public import TauCeti.Combinatorics.SimpleGraph.Hamming
import TauCeti.Combinatorics.SimpleGraph.Diam

/-!
# The facet graph of the boundary of a cross-polytope

Partition `ι × Q` into the blocks `{i} × Q`. The transversals of this partition, the sets that
meet every block in exactly one point, are the graphs of the functions `ι → Q`. They are the facets
of the join of `|ι|` copies of the discrete complex on `Q`; for a two-element `Q` this join is the
boundary complex of the cross-polytope of dimension `|ι|`, with the two points of a block as
opposite vertices, and for `|ι| = 3` it is the boundary of the octahedron.

The transversals form a normal complex, and for `ι = Fin d` the facet graph is the Hamming graph
`H(d, |Q|)`. In particular the facet graph of the boundary of the `d`-dimensional cross-polytope
is the `d`-dimensional hypercube. Its diameter is `d = 2 * d - d`, the number of vertices minus the
rank, so the boundaries of cross-polytopes attain the Hirsch bound.

## Main definitions

* `TauCeti.transversalFamily ι Q`: the transversals of the blocks `{i} × Q` of `ι × Q`.
* `TauCeti.transversalFamilyEquiv`: the bijection between functions and transversals which sends a
  function to its graph.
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

variable {ι Q : Type*} [Fintype ι] [DecidableEq ι] [Fintype Q] [DecidableEq Q]

variable (ι Q) in
/-- The transversals of the partition of `ι × Q` into the blocks `{i} × Q`: the sets that meet
every block in exactly one point, that is, the graphs of the functions `ι → Q`. For a two-element
`Q` these are the facets of the boundary of the cross-polytope of dimension `|ι|`. -/
def transversalFamily : Finset (Finset (ι × Q)) :=
  univ.image fun f : ι → Q ↦ ({p | f p.1 = p.2} : Finset (ι × Q))

/-- A set is a transversal when it has exactly one point in each block `{i} × Q`. -/
@[simp]
theorem mem_transversalFamily {s : Finset (ι × Q)} :
    s ∈ transversalFamily ι Q ↔ ∀ i, ∃! q, (i, q) ∈ s := by
  simp only [transversalFamily, mem_image, mem_univ, true_and]
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨f, rfl⟩ i
    simp
  · choose f hf hf' using h
    refine ⟨f, ext fun p ↦ ?_⟩
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun hp ↦ by rw [← Prod.mk.eta (p := p), ← hp]; exact hf _, fun hp ↦ (hf' _ _ hp).symm⟩

variable (ι Q) in
/-- Functions `ι → Q` correspond to transversals of the blocks `{i} × Q`: a function corresponds to
its graph. -/
noncomputable def transversalFamilyEquiv : (ι → Q) ≃ transversalFamily ι Q :=
  Equiv.ofBijective
    (fun f ↦ ⟨({p | f p.1 = p.2} : Finset (ι × Q)), mem_transversalFamily.2 fun i ↦ by simp⟩)
    ⟨fun f g h ↦ funext fun i ↦ by
      have hi := Finset.ext_iff.1 (congrArg Subtype.val h) (i, g i)
      simpa using hi, fun ⟨s, hs⟩ ↦ by
      obtain ⟨f, -, hf⟩ := mem_image.1 (by rwa [transversalFamily] at hs)
      exact ⟨f, Subtype.ext hf⟩⟩

/-- The transversal of `f` consists of the points `(i, f i)`. -/
@[simp]
theorem mem_transversalFamilyEquiv {f : ι → Q} {p : ι × Q} :
    p ∈ (transversalFamilyEquiv ι Q f : Finset (ι × Q)) ↔ f p.1 = p.2 := by
  have h : (transversalFamilyEquiv ι Q f : Finset (ι × Q)) = ({p | f p.1 = p.2} : Finset (ι × Q)) :=
    rfl
  rw [h, mem_filter_univ]

/-- The points of the transversal of `f` outside that of `g` are as many as the coordinates in which
`f` and `g` differ. -/
theorem card_transversalFamilyEquiv_sdiff (f g : ι → Q) :
    #((transversalFamilyEquiv ι Q f : Finset (ι × Q)) \ transversalFamilyEquiv ι Q g) =
      hammingDist f g := by
  symm
  refine card_nbij' (fun i ↦ (i, f i)) Prod.fst ?_ ?_ ?_ ?_ <;>
    simp +contextual [Set.MapsTo, Set.LeftInvOn, Prod.ext_iff, eq_comm]

/-- A transversal has one point for each element of `ι`. -/
theorem card_eq_of_mem_transversalFamily {s : Finset (ι × Q)} (hs : s ∈ transversalFamily ι Q) :
    #s = Fintype.card ι := by
  rw [mem_transversalFamily] at hs
  exact card_nbij Prod.fst (fun _ _ ↦ mem_univ _)
    (fun p hp q hq h ↦ Prod.ext h ((hs p.1).unique hp (by rw [h]; exact hq)))
    fun i _ ↦ ⟨(i, (hs i).choose), (hs i).choose_spec.1, rfl⟩

variable (ι Q) in
/-- There are `|Q| ^ |ι|` transversals. -/
@[simp]
theorem card_transversalFamily : #(transversalFamily ι Q) = Fintype.card Q ^ Fintype.card ι := by
  rw [← Fintype.card_coe, ← Fintype.card_congr (transversalFamilyEquiv ι Q), Fintype.card_fun]

variable (ι Q) in
/-- **The transversals of the blocks `{i} × Q` form a normal complex.** For a two-element `Q` this
says that the boundary of a cross-polytope is normal. -/
theorem isNormalComplex_transversalFamily : (transversalFamily ι Q).IsNormalComplex := by
  refine isNormalComplex_of_exists_exchange fun X hX Y hY hXY ↦ ?_
  obtain ⟨f, hf⟩ := (transversalFamilyEquiv ι Q).surjective ⟨X, hX⟩
  obtain ⟨g, hg⟩ := (transversalFamilyEquiv ι Q).surjective ⟨Y, hY⟩
  obtain rfl : (transversalFamilyEquiv ι Q f : Finset (ι × Q)) = X := congrArg Subtype.val hf
  obtain rfl : (transversalFamilyEquiv ι Q g : Finset (ι × Q)) = Y := congrArg Subtype.val hg
  obtain ⟨i, hi⟩ : ∃ i, f i ≠ g i := Function.ne_iff.1 fun h ↦ hXY (by rw [h])
  refine ⟨(i, f i), by simp [hi.symm], (i, g i), by simp [hi], ?_⟩
  convert (transversalFamilyEquiv ι Q (Function.update f i (g i))).property using 1
  ext ⟨j, q⟩
  obtain rfl | hj := eq_or_ne j i
  · simp only [mem_insert, mem_erase, mem_transversalFamilyEquiv, Function.update_self,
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
    rw [facetGraph_adj, card_transversalFamilyEquiv_sdiff, card_transversalFamilyEquiv_sdiff,
      hammingDist_comm g f, and_self, SimpleGraph.hammingGraph_adj]

/-- The isomorphism from the Hamming graph sends a word to its graph. -/
@[simp]
theorem hammingGraphIsoFacetGraph_apply {d : ℕ} (f : Fin d → Q) :
    hammingGraphIsoFacetGraph d Q f = transversalFamilyEquiv (Fin d) Q f :=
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
