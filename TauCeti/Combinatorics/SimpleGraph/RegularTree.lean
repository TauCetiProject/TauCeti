/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import TauCeti.Algebra.Cluster.ExchangeGraph
import TauCeti.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Combinatorics.SimpleGraph.Covering

/-!
# The regular tree

The reduced words over an alphabet `K`, the words without two equal adjacent letters, are the
vertices of the tree `TauCeti.Mutation.mutationTree K`, in which a word is adjacent to the words
obtained by appending a letter or removing the last one
(`TauCeti.Mutation.mutationTree_adj_iff`). The neighbours of each vertex correspond to the letters.
Up to isomorphism this is the only tree whose neighbourhoods all have the cardinality of `K`. For
`K = Fin k` it is the `k`-regular tree `SimpleGraph.regularTree k`. For `k = 0` this is one vertex,
for `k = 1` one edge, and for `k = 2` the two-way infinite path.

## Main definitions

* `SimpleGraph.regularTree k`: the `k`-regular tree.

## Main results

* `TauCeti.Mutation.encard_neighborSet_mutationTree`: every vertex of the tree of reduced words
  over `K` has as many neighbours as `K` has elements.
* `SimpleGraph.IsTree.nonempty_iso_mutationTree`: a tree whose neighbourhoods are all in bijection
  with `K` is isomorphic to the tree of reduced words over `K`.
* `SimpleGraph.regularTree_spec`: `regularTree k` is a tree in which every vertex has exactly `k`
  neighbours, and every such tree is isomorphic to it.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer Universitext (2012), §6.4,
  p. 95.
-/

public section

open LinearAlgebra.FreeProduct LinearAlgebra.FreeProduct.ReducedWord TauCeti.Mutation

universe u

/-- Every vertex of the tree of reduced words over `K` has as many neighbours as `K` has
elements. -/
@[simp]
theorem TauCeti.Mutation.encard_neighborSet_mutationTree {K : Type*} [DecidableEq K]
    (w : ReducedWord K) : ((mutationTree K).neighborSet w).encard = ENat.card K :=
  (ENat.card_congr (neighborSetEquiv w)).symm

namespace SimpleGraph

section Uniqueness

variable {K : Type*} [DecidableEq K] {W : Type*} {T : SimpleGraph W}

/-! Let `e v` be a bijection of `K` with the neighbourhood of `v`, for every vertex `v` of `T`. A
reduced word is read as directions for a walk in `T`: at each step the letters label the neighbours
of the current vertex, and the letter just read labels the vertex that the walk came from. -/

/-- The current vertex of `T` with a labelling of its neighbours by `K`, after the step in
direction `k`. The new labelling is that of `e`, changed so that `k` labels the vertex left. -/
private noncomputable def labelledStep (e : ∀ v, K ≃ T.neighborSet v)
    (s : Σ v, K ≃ T.neighborSet v) (k : K) : Σ v, K ≃ T.neighborSet v :=
  ⟨s.2 k, (e (s.2 k)).setValue k ⟨s.1, (s.2 k).property.symm⟩⟩

/-- The labelled vertex of `T` reached from `r` by the directions in the word `w`. -/
private noncomputable def labelledVertex (e : ∀ v, K ≃ T.neighborSet v) (r : W)
    (w : ReducedWord K) : Σ v, K ≃ T.neighborSet v :=
  w.toList.foldl (labelledStep e) ⟨r, e r⟩

private theorem labelledVertex_of_toList_eq_append (e : ∀ v, K ≃ T.neighborSet v) (r : W)
    {v w : ReducedWord K} {k : K} (h : w.toList = v.toList ++ [k]) :
    labelledVertex e r w = labelledStep e (labelledVertex e r v) k := by
  rw [labelledVertex, h, List.foldl_concat, labelledVertex]

/-- The neighbour of `w` in direction `k` is sent to the neighbour with label `k`. -/
private theorem labelledVertex_step_fst (e : ∀ v, K ≃ T.neighborSet v) (r : W) (k : K)
    (w : ReducedWord K) :
    (labelledVertex e r (step k w)).1 = (labelledVertex e r w).2 k := by
  rcases toList_step_cases k w with h | h
  · rw [labelledVertex_of_toList_eq_append e r h, labelledStep, Equiv.setValue_eq]
  · rw [labelledVertex_of_toList_eq_append e r h, labelledStep]

/-- **Uniqueness of the regular tree.** A tree in which the neighbourhood of every vertex is in
bijection with `K` is isomorphic to the tree of reduced words over `K`. -/
theorem IsTree.nonempty_iso_mutationTree (hT : T.IsTree)
    (h : ∀ v, Nonempty (K ≃ T.neighborSet v)) : Nonempty (T ≃g mutationTree K) := by
  let e (v : W) : K ≃ T.neighborSet v := (h v).some
  obtain ⟨r⟩ := hT.connected.nonempty
  let f : mutationTree K →g T :=
    { toFun w := (labelledVertex e r w).1
      map_rel' := by
        intro w v h
        obtain ⟨k, rfl⟩ := mutationTree_adj.1 h
        rw [labelledVertex_step_fst]
        exact ((labelledVertex e r w).2 k).property }
  have hf : f.IsCovering := Hom.isCovering_of_bijOn_neighborSet hT.connected.preconnected fun w ↦ by
    refine ⟨fun _ hv ↦ f.map_adj hv, ?_, fun y hy ↦ ?_⟩
    · intro u hu v hv hjk
      obtain ⟨j, rfl⟩ := mutationTree_adj.1 hu
      obtain ⟨k, rfl⟩ := mutationTree_adj.1 hv
      have hjk : (labelledVertex e r (step j w)).1 = (labelledVertex e r (step k w)).1 := hjk
      rw [labelledVertex_step_fst, labelledVertex_step_fst] at hjk
      rw [(labelledVertex e r w).2.injective (Subtype.ext hjk)]
    · obtain ⟨k, hk⟩ := (labelledVertex e r w).2.surjective ⟨y, hy⟩
      exact ⟨step k w, mutationTree_adj_step k w,
        (labelledVertex_step_fst e r k w).trans (congrArg Subtype.val hk)⟩
  exact ⟨(hf.isoOfInjective (hT.isAcyclic.injective_of_injOn_neighborSet
    mutationTree_connected.preconnected f fun w ↦ (hf.bijOn_neighborSet w).injOn)).symm⟩

end Uniqueness

/-- The `k`-regular tree: the tree of reduced words over `Fin k`, in which a word is adjacent to
the words obtained by appending a letter or removing the last one. The empty word serves as its
root. -/
abbrev regularTree (k : ℕ) : SimpleGraph (ReducedWord (Fin k)) := mutationTree (Fin k)

/-- **The regular tree.** `regularTree k` is a tree, every vertex has exactly `k` neighbours, and
every tree in which each vertex has exactly `k` neighbours is isomorphic to it. Neighbourhoods are
counted with `Set.encard`, so a vertex of infinite degree does not count as having `0`
neighbours. -/
theorem regularTree_spec (k : ℕ) :
    (regularTree k).IsTree ∧ (∀ v, ((regularTree k).neighborSet v).encard = k) ∧
      ∀ {W : Type u} (T : SimpleGraph W), T.IsTree →
        (∀ v, (T.neighborSet v).encard = k) → Nonempty (T ≃g regularTree k) := by
  refine ⟨mutationTree_isTree, fun v ↦ by simp, fun T hT h ↦
    hT.nonempty_iso_mutationTree fun v ↦ ?_⟩
  have := (Set.finite_of_encard_eq_coe (h v)).to_subtype
  refine ⟨(Finite.equivFinOfCardEq ?_).symm⟩
  rw [Nat.card_coe_set_eq, Set.ncard, h v, ENat.toNat_natCast]

end SimpleGraph
