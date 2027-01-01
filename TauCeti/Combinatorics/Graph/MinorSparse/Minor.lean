/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Graph.Simple
public import TauCeti.Combinatorics.Graph.MinorSparse.Basic
public import TauCeti.Combinatorics.Graph.Connectivity.ConnectedFamily.Minor
import TauCeti.Combinatorics.SimpleGraph.Minor.Density

/-!
# The minor form of minor-sparsity

A multigraph `G` is `(c, k)`-minor-sparse when the quotient graph of every connected family of
vertex sets, on `s` members, has at most `c (s + k)` edges. The quotient graphs of connected
families are, up to adding edges, exactly the minors of the simple graph `G^s` underlying `G` on
finite vertex types; the bridge lemmas are in
`TauCeti.Combinatorics.Graph.Connectivity.ConnectedFamily.Minor`. Hence `G` is
`(c, k)`-minor-sparse if and only if every simple graph `H` on a finite type `W` that is a minor of
`G^s` has at most `c (|W| + k)` edges.

So minor-sparsity depends only on which simple graphs are minors of `G^s`. It passes to every
multigraph whose simplification is a minor of `G^s`, in particular to the multigraph read from a
minor of `G^s`, and it is invariant under isomorphisms of simplifications and of multigraphs.
By Mader's bound, excluding a finite minor gives minor-sparsity.

## Main results

* `Graph.IsMinorSparse.ncard_edgeSet_le_of_isMinor`: a minor `H` on a finite type `W` of the
  simplification of a `(c, k)`-minor-sparse multigraph has at most `c (|W| + k)` edges.
* `Graph.isMinorSparse_iff_forall_isMinor`: **the minor form of minor-sparsity**.
* `Graph.isMinorSparse_iff_forall_isMinor_fin`: the minor form, tested on the vertex types `Fin n`.
* `Graph.IsMinorSparse.of_isMinor`: minor-sparsity passes to every multigraph whose simplification
  is a minor of the simplification of `G`.
* `Graph.IsMinorSparse.ofSimpleGraph`: a minor `H` of the simplification of a `(c, k)`-minor-sparse
  multigraph, read as a multigraph, is `(c, k)`-minor-sparse.
* `Graph.isMinorSparse_ofSimpleGraph_toSimpleGraph_iff`, `Graph.isMinorSparse_iff_of_iso`,
  `Graph.Iso.isMinorSparse_iff`: minor-sparsity depends only on the simplification, up to
  isomorphism.
* `Graph.isMinorSparse_of_not_isMinor`: a multigraph without a given minor on `t` vertices is
  `(2 ^ (t - 3), 0)`-minor-sparse.

## References

* R. Diestel, *Graph Theory*, 6th edition, Springer, Proposition 7.2.1.
-/

public section

universe u

namespace Graph

variable {V : Type u} {E V' E' W : Type*} {G : Graph V E} {G' : Graph V' E'} {c k : ℝ}

/-- The number of edges of a minor `H` on a finite type `W` of the simplification of a
`(c, k)`-minor-sparse multigraph is at most `c (|W| + k)`. -/
theorem IsMinorSparse.ncard_edgeSet_le_of_isMinor (hG : G.IsMinorSparse c k) [Finite W]
    {H : SimpleGraph W} (h : G.toSimpleGraph.IsMinor H) :
    (H.edgeSet.ncard : ℝ) ≤ c * (Nat.card W + k) := by
  obtain ⟨S, hS, f, hf⟩ := exists_isConnectedFamily_of_isMinor h
  have hedge : H.edgeSet.ncard ≤ (G.quotientGraph S).edgeSet.ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_le_card_of_injective _ (SimpleGraph.Hom.mapEdgeSet.injective f hf.injective)
  rw [Nat.card_eq_of_bijective f hf, Nat.card_eq_finsetCard]
  exact (Nat.cast_le.mpr hedge).trans (isMinorSparse_iff.mp hG S hS)

/-- **The minor form of minor-sparsity.** A multigraph `G` is `(c, k)`-minor-sparse if and only if
every simple graph `H` on a finite type `W` that is a minor of the simplification of `G` has at most
`c (|W| + k)` edges. The types `W` range over the universe of the vertex type of `G`, which contains
the quotient graphs. -/
theorem isMinorSparse_iff_forall_isMinor :
    G.IsMinorSparse c k ↔ ∀ (W : Type u) [Finite W] (H : SimpleGraph W),
      G.toSimpleGraph.IsMinor H → (H.edgeSet.ncard : ℝ) ≤ c * (Nat.card W + k) := by
  refine ⟨fun hG W _ H h ↦ hG.ncard_edgeSet_le_of_isMinor h, fun h ↦ isMinorSparse_iff.mpr
    fun S hS ↦ ?_⟩
  simpa [Nat.card_eq_finsetCard] using h S (G.quotientGraph S) hS.isMinor_quotientGraph

/-- The minor form of minor-sparsity, tested on the vertex types `Fin n`. By
`Graph.IsMinorSparse.ncard_edgeSet_le_of_isMinor` the bound then holds for minors on every finite
vertex type. -/
theorem isMinorSparse_iff_forall_isMinor_fin : G.IsMinorSparse c k ↔
    ∀ (n : ℕ) (H : SimpleGraph (Fin n)), G.toSimpleGraph.IsMinor H →
      (H.edgeSet.ncard : ℝ) ≤ c * (n + k) := by
  refine ⟨fun hG n H h ↦ by simpa using hG.ncard_edgeSet_le_of_isMinor h,
    fun h ↦ isMinorSparse_iff_forall_isMinor.mpr fun W _ H hH ↦ ?_⟩
  let e := SimpleGraph.Iso.map (Finite.equivFin W) H
  refine le_trans (mod_cast ?_) (h _ _ (hH.trans (.of_injective e.symm.toHom e.symm.injective)))
  exact (Set.ncard_congr' e.mapEdgeSet).le

/-- Minor-sparsity passes from `G` to every multigraph `G'` whose simplification is a minor of the
simplification of `G`. -/
theorem IsMinorSparse.of_isMinor (hG : G.IsMinorSparse c k)
    (h : G.toSimpleGraph.IsMinor G'.toSimpleGraph) : G'.IsMinorSparse c k :=
  isMinorSparse_iff.mpr fun S hS ↦ by
    simpa [Nat.card_eq_finsetCard] using
      hG.ncard_edgeSet_le_of_isMinor (h.trans hS.isMinor_quotientGraph)

/-- **Closure under minors.** A minor `H` of the simplification of a `(c, k)`-minor-sparse
multigraph, read as a multigraph, is `(c, k)`-minor-sparse. -/
theorem IsMinorSparse.ofSimpleGraph (hG : G.IsMinorSparse c k) {H : SimpleGraph W}
    (h : G.toSimpleGraph.IsMinor H) : (Graph.ofSimpleGraph H).IsMinorSparse c k :=
  hG.of_isMinor <| h.trans <| .of_injective (toSimpleGraphOfSimpleGraphIso H).toHom
    (toSimpleGraphOfSimpleGraphIso H).injective

/-- Minor-sparsity is invariant under isomorphisms of simplifications. -/
theorem isMinorSparse_iff_of_iso (e : G.toSimpleGraph ≃g G'.toSimpleGraph) :
    G.IsMinorSparse c k ↔ G'.IsMinorSparse c k :=
  ⟨fun hG ↦ hG.of_isMinor (.of_injective e.symm.toHom e.symm.injective),
    fun hG' ↦ hG'.of_isMinor (.of_injective e.toHom e.injective)⟩

/-- A multigraph is `(c, k)`-minor-sparse if and only if its simplification, read as a multigraph,
is. -/
@[simp]
theorem isMinorSparse_ofSimpleGraph_toSimpleGraph_iff :
    (Graph.ofSimpleGraph G.toSimpleGraph).IsMinorSparse c k ↔ G.IsMinorSparse c k :=
  isMinorSparse_iff_of_iso (toSimpleGraphOfSimpleGraphIso G.toSimpleGraph)

/-- Minor-sparsity is invariant under isomorphisms of multigraphs. -/
theorem Iso.isMinorSparse_iff (f : Iso G G') : G.IsMinorSparse c k ↔ G'.IsMinorSparse c k :=
  isMinorSparse_iff_of_iso f.toSimpleGraphIso

/-- **Excluded minors give minor-sparsity.** Let `H` be a graph on `t` vertices. A multigraph,
finite or not, without an `H` minor is `(2 ^ (t - 3), 0)`-minor-sparse. -/
theorem isMinorSparse_of_not_isMinor [Finite W] {H : SimpleGraph W}
    (h : ¬ G.toSimpleGraph.IsMinor H) : G.IsMinorSparse (2 ^ (Nat.card W - 3)) 0 := by
  refine isMinorSparse_iff.mpr fun S hS ↦ ?_
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp [Subsingleton.elim (G.quotientGraph ∅) ⊥]
  have := hne.to_subtype
  by_contra! hlt
  refine h (hS.isMinor_quotientGraph.trans (SimpleGraph.isMinor_of_two_pow_mul_natCard_le H ?_))
  rw [add_zero] at hlt
  rw [Nat.card_eq_finsetCard]
  exact_mod_cast hlt.le

end Graph
