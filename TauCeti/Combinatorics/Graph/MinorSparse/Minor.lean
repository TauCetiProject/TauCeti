/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Graph.MinorSparse.Basic
import TauCeti.Combinatorics.SimpleGraph.Minor.Density

/-!
# Minor-sparsity and minors

Minor-sparsity of a multigraph is defined through the quotient graphs of its connected families.
This file proves that it is a bound on the number of edges of every finite minor of the underlying
simple graph. Hence it passes to arbitrary minors, finite or not, and excluding a finite minor gives
minor-sparsity.

## Main results

* `Graph.isMinorSparse_iff_forall_isMinor`: a multigraph is `(c, k)`-minor-sparse if and only if
  every finite minor of its underlying simple graph, on `n` vertices say, has at most `c (n + k)`
  edges.
* `Graph.IsMinorSparse.of_isMinor`: minor-sparsity passes to minors, finite or not.
* `Graph.isMinorSparse_of_not_isMinor`: a multigraph without a given minor on `t` vertices is
  `(2 ^ (t - 3), 0)`-minor-sparse.

## References

* R. Diestel, *Graph Theory*, 6th edition, Springer, Proposition 7.2.1.
-/

public section

namespace Graph

variable {V E V' E' W : Type*} {G : Graph V E} {G' : Graph V' E'} {H : SimpleGraph W} {c k : ℝ}

/-- A finite minor, on `n` vertices say, of the underlying simple graph of a `(c, k)`-minor-sparse
multigraph has at most `c (n + k)` edges. -/
theorem IsMinorSparse.ncard_edgeSet_le_of_isMinor [Finite W] (hG : G.IsMinorSparse c k)
    (h : G.toSimpleGraph.IsMinor H) : (H.edgeSet.ncard : ℝ) ≤ c * (Nat.card W + k) := by
  obtain ⟨S, hS, f, hf⟩ := isMinor_toSimpleGraph_iff_exists_isConnectedFamily.mp h
  rw [Nat.card_eq_of_bijective f hf, Nat.card_eq_finsetCard]
  refine le_trans (mod_cast ?_) (isMinorSparse_iff.mp hG S hS)
  simpa only [Nat.card_coe_set_eq] using
    Nat.card_le_card_of_injective _ (SimpleGraph.Hom.mapEdgeSet.injective f hf.1)

/-- **The minor form of minor-sparsity.** A multigraph is `(c, k)`-minor-sparse if and only if every
finite minor of its underlying simple graph, on `n` vertices say, has at most `c (n + k)` edges. It
suffices to test minors on the vertex types `Fin n`; by
`Graph.IsMinorSparse.ncard_edgeSet_le_of_isMinor` the bound then holds for minors on every finite
vertex type. -/
theorem isMinorSparse_iff_forall_isMinor : G.IsMinorSparse c k ↔
    ∀ (n : ℕ) (H : SimpleGraph (Fin n)), G.toSimpleGraph.IsMinor H →
      (H.edgeSet.ncard : ℝ) ≤ c * (n + k) := by
  refine ⟨fun hG n H h ↦ by simpa using hG.ncard_edgeSet_le_of_isMinor h,
    fun h ↦ isMinorSparse_iff.mpr fun S hS ↦ ?_⟩
  let e := SimpleGraph.Iso.map S.equivFin (G.quotientGraph S)
  refine le_trans (mod_cast ?_) (h _ _ (hS.isMinor_quotientGraph.trans
    (.of_injective e.symm.toHom e.symm.injective)))
  exact (Set.ncard_congr' e.mapEdgeSet).le

/-- **Minor-sparsity passes to minors**: if the underlying simple graph of `G'` is a minor of that
of `G`, then `G'` inherits minor-sparsity from `G`. -/
theorem IsMinorSparse.of_isMinor (hG : G.IsMinorSparse c k)
    (h : G.toSimpleGraph.IsMinor G'.toSimpleGraph) : G'.IsMinorSparse c k :=
  isMinorSparse_iff_forall_isMinor.mpr fun n H hH ↦
    isMinorSparse_iff_forall_isMinor.mp hG n H (h.trans hH)

/-- A minor `H` of a minor-sparse multigraph is minor-sparse with the same constants, as a
multigraph. -/
theorem IsMinorSparse.ofSimpleGraph_of_isMinor (hG : G.IsMinorSparse c k)
    (h : G.toSimpleGraph.IsMinor H) : (Graph.ofSimpleGraph H).IsMinorSparse c k :=
  let e := toSimpleGraphOfSimpleGraphIso H
  hG.of_isMinor (h.trans (.of_injective e.toHom e.injective))

/-- Minor-sparsity depends only on the isomorphism class of the underlying simple graph. -/
theorem isMinorSparse_congr (e : G.toSimpleGraph ≃g G'.toSimpleGraph) :
    G.IsMinorSparse c k ↔ G'.IsMinorSparse c k :=
  ⟨fun h ↦ h.of_isMinor (.of_injective e.symm.toHom e.symm.injective),
    fun h ↦ h.of_isMinor (.of_injective e.toHom e.injective)⟩

/-- A multigraph is minor-sparse exactly when its underlying simple graph is. -/
@[simp]
theorem isMinorSparse_ofSimpleGraph_toSimpleGraph :
    (Graph.ofSimpleGraph G.toSimpleGraph).IsMinorSparse c k ↔ G.IsMinorSparse c k :=
  isMinorSparse_congr (toSimpleGraphOfSimpleGraphIso _)

/-- **Excluded minors give minor-sparsity.** Let `H` be a graph on `t` vertices. A multigraph,
finite or not, without an `H` minor is `(2 ^ (t - 3), 0)`-minor-sparse. -/
theorem isMinorSparse_of_not_isMinor [Finite W] (h : ¬ G.toSimpleGraph.IsMinor H) :
    G.IsMinorSparse (2 ^ (Nat.card W - 3)) 0 := by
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
