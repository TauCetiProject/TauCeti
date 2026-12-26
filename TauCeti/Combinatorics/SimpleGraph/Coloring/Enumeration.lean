/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.SetTheory.Cardinal.NatCard
import TauCeti.Combinatorics.SimpleGraph.Coloring.Constructions
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Decomposition

/-!
# Counting labelled colourable graphs

The number `c n` of `k`-colourable graphs on a vertex type with `n` elements depends only on `n`.
A `k`-colourable graph `G` with a chosen set `s` of vertices such that no edge of `G` joins `s` to
its complement amounts to a `k`-colourable graph on `s` and one on the complement. So the number of
pairs `(G, s)` on `n` labelled vertices is the binomial convolution `∑ⱼ (n choose j) c j c (n - j)`.

## Main results

* `SimpleGraph.natCard_colorable_eq_natCard_fin`: the number of `k`-colourable graphs depends only
  on the number of vertices.
* `SimpleGraph.natCard_colorable_and_forall_not_adj`: the number of `k`-colourable graphs with no
  edge between a given set and its complement, as a product.
* `SimpleGraph.natCard_sigma_colorable_set`: the number of `k`-colourable graphs with a chosen set
  of vertices that no edge leaves, as a binomial convolution.
-/

public section

open Finset

namespace SimpleGraph

variable {V : Type*}

/-- The number of `k`-colourable graphs on a finite vertex type depends only on its size. -/
theorem natCard_colorable_eq_natCard_fin (V : Type*) [Finite V] (k : ℕ) :
    Nat.card {G : SimpleGraph V // G.Colorable k} =
      Nat.card {G : SimpleGraph (Fin (Nat.card V)) // G.Colorable k} := by
  refine Nat.card_congr ((Finite.equivFin V).simpleGraph.subtypeEquiv fun G ↦ ?_)
  rw [Equiv.simpleGraph_apply]
  exact (colorable_congr (Iso.comap (Finite.equivFin V).symm G)).symm

/-- The `k`-colourable graphs with no edge between `s` and its complement are counted by pairs of a
`k`-colourable graph on `s` and one on the complement. -/
theorem natCard_colorable_and_forall_not_adj {s : Set V} (k : ℕ) :
    Nat.card {G : SimpleGraph V // G.Colorable k ∧ ∀ v ∈ s, ∀ w ∉ s, ¬G.Adj v w} =
      Nat.card {G : SimpleGraph s // G.Colorable k} *
        Nat.card {G : SimpleGraph ↥sᶜ // G.Colorable k} := by
  rw [← Nat.card_prod]
  refine Nat.card_congr <| (Equiv.subtypeEquivRight fun _ ↦ and_comm).trans <|
    (Equiv.subtypeSubtypeEquivSubtypeInter _ _).symm.trans <|
    (induceComplEquiv.subtypeEquiv
      (q := fun p ↦ p.1.Colorable k ∧ p.2.Colorable k) fun G ↦ ?_).trans
      (Equiv.subtypeProdEquivProd (p := (Colorable · k)) (q := (Colorable · k)))
  rw [induceComplEquiv_apply]
  exact colorable_iff_induce_and_induce_compl G.property

/-- The `k`-colourable graphs on `n` labelled vertices with a chosen set of vertices that no edge
leaves are counted by the size `j` of that set: they number `∑ⱼ (n choose j) c j c (n - j)`, where
`c m` is the number of `k`-colourable graphs on `m` labelled vertices. -/
theorem natCard_sigma_colorable_set (V : Type*) [Finite V] (k : ℕ) :
    Nat.card (Σ G : {G : SimpleGraph V // G.Colorable k},
        {s : Set V // ∀ v ∈ s, ∀ w ∉ s, ¬G.val.Adj v w}) =
      ∑ j ∈ range (Nat.card V + 1), (Nat.card V).choose j *
        (Nat.card {G : SimpleGraph (Fin j) // G.Colorable k} *
          Nat.card {G : SimpleGraph (Fin (Nat.card V - j)) // G.Colorable k}) := by
  classical
  have := Fintype.ofFinite V
  -- Choose the set first, and then the graph.
  let e : (Σ G : {G : SimpleGraph V // G.Colorable k},
      {s : Set V // ∀ v ∈ s, ∀ w ∉ s, ¬G.val.Adj v w}) ≃
      Σ s : Finset V, {G : SimpleGraph V //
        G.Colorable k ∧ ∀ v ∈ (s : Set V), ∀ w ∉ (s : Set V), ¬G.Adj v w} :=
    { toFun p := ⟨p.2.val.toFinset, p.1.val, p.1.property, by simpa using p.2.property⟩
      invFun q := ⟨⟨q.2.val, q.2.property.1⟩, q.1, q.2.property.2⟩
      left_inv p := Sigma.subtype_ext rfl (Set.coe_toFinset _)
      right_inv q := Sigma.subtype_ext (by simp) rfl }
  have hcard (s : Finset V) : Nat.card {G : SimpleGraph V //
      G.Colorable k ∧ ∀ v ∈ (s : Set V), ∀ w ∉ (s : Set V), ¬G.Adj v w} =
      Nat.card {G : SimpleGraph (Fin #s) // G.Colorable k} *
        Nat.card {G : SimpleGraph (Fin (Nat.card V - #s)) // G.Colorable k} := by
    rw [natCard_colorable_and_forall_not_adj, natCard_colorable_eq_natCard_fin ↥(s : Set V),
      natCard_colorable_eq_natCard_fin ↥(s : Set V)ᶜ, Nat.card_coe_set_eq, Nat.card_coe_set_eq,
      Set.ncard_compl, Set.ncard_coe_finset]
  rw [Nat.card_congr e, Nat.card_sigma, sum_congr rfl fun s _ ↦ hcard s, ← powerset_univ,
    sum_powerset_apply_card (fun j ↦ Nat.card {G : SimpleGraph (Fin j) // G.Colorable k} *
      Nat.card {G : SimpleGraph (Fin (Nat.card V - j)) // G.Colorable k}), card_univ,
    Nat.card_eq_fintype_card (α := V)]
  simp only [smul_eq_mul]

end SimpleGraph
