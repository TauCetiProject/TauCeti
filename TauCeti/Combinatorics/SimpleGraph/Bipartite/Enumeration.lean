/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Nat.Choose.Sum
import TauCeti.Combinatorics.SimpleGraph.Bipartite.Basic
import TauCeti.Combinatorics.SimpleGraph.Coloring.Constructions
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Decomposition
import TauCeti.Combinatorics.SimpleGraph.Finite

/-!
# Counting labelled bipartite graphs

There are `2 ^ (#s * #t)` graphs all of whose edges join `s` to `t`, for disjoint finite sets `s`
and `t` of vertices. Choosing `s` among the subsets of an `n`-element vertex type and taking for
`t` its complement, the graphs on `n` labelled vertices with a chosen proper two-colouring number
`∑ₖ (n choose k) 2 ^ (k (n - k))`.

The number `β n` of graphs on `n` labelled vertices that have a proper two-colouring, without
choosing one, satisfies

`∑ⱼ (n choose j) β j β (n - j) = ∑ₖ (n choose k) 2 ^ (k (n - k))`.

The left side counts the pairs of a two-colourable graph `G` and a set `s` of vertices with no edge
of `G` between `s` and its complement, since `G` then amounts to a two-colourable graph on `s` and
one on the complement. For a fixed `G` with a two-colouring `c₀`, such sets `s` correspond to the
two-colourings `c` of `G`: `s` is the set where `c` agrees with `c₀`
(`SimpleGraph.Coloring.agreementEquiv`).

## Main results

* `SimpleGraph.natCard_isBipartiteWith`: the number of graphs that are bipartite with given
  finite sides.
* `SimpleGraph.natCard_sigma_coloring_bool`: the number of graphs with a chosen two-colouring.
* `SimpleGraph.natCard_sigma_colorable_set`: the number of `k`-colourable graphs with a chosen set
  of vertices that no edge leaves, as a binomial convolution.
* `SimpleGraph.sum_choose_mul_natCard_colorable_two`: the displayed identity.

## References

* Herbert S. Wilf, *generatingfunctionology*, second edition, Academic Press, 1994, §3.11,
  pp. 87–89, which proves the identity in the form of Theorem 3.11.1 by counting the
  two-colourings of a graph through its connected components.
-/

public section

open Finset

namespace SimpleGraph

variable {V : Type*}

/-! ### Graphs with a chosen two-colouring -/

/-- For disjoint finite sets `s` and `t` of vertices there are `2 ^ (#s * #t)` graphs all of whose
edges join `s` to `t`. -/
theorem natCard_isBipartiteWith {s t : Set V} [Finite s] [Finite t] (h : Disjoint s t) :
    Nat.card {G : SimpleGraph V // G.IsBipartiteWith s t} = 2 ^ (s.ncard * t.ncard) := by
  -- These are the graphs contained in `(⊤ : SimpleGraph V).between s t`.
  have hle (G : SimpleGraph V) :
      G.IsBipartiteWith s t ↔ ⊥ ≤ G ∧ G ≤ (⊤ : SimpleGraph V).between s t :=
    ⟨fun hG ↦ ⟨bot_le, fun _ _ hvw ↦ between_adj.2 ⟨hvw.ne, hG.mem_of_adj hvw⟩⟩,
      fun hG ↦ ⟨h, fun _ _ hvw ↦ (between_adj.1 (hG.2 hvw)).2⟩⟩
  have hfin : Finite
      ↥(((⊤ : SimpleGraph V).between s t).edgeSet \ (⊥ : SimpleGraph V).edgeSet) := by
    rw [edgeSet_bot, Set.sdiff_empty, edgeSet_top_between h]
    exact ((s.toFinite.prod t.toFinite).image _).to_subtype
  rw [Nat.card_congr (Equiv.subtypeEquivRight hle), card_subtype_le_le bot_le, edgeSet_bot,
    Set.sdiff_empty, ncard_edgeSet_top_between h]

/-- The graphs on `n` labelled vertices with a chosen proper two-colouring number
`∑ₖ (n choose k) 2 ^ (k (n - k))`, by the size `k` of the first colour class. -/
theorem natCard_sigma_coloring_bool (V : Type*) [Finite V] :
    Nat.card (Σ G : SimpleGraph V, G.Coloring Bool) =
      ∑ k ∈ range (Nat.card V + 1), (Nat.card V).choose k * 2 ^ (k * (Nat.card V - k)) := by
  classical
  have := Fintype.ofFinite V
  -- A graph with a two-colouring is a set `s`, the first colour class, with a graph all of whose
  -- edges join `s` to its complement.
  let e : (Σ G : SimpleGraph V, G.Coloring Bool) ≃
      Σ s : Finset V, {G : SimpleGraph V // G.IsBipartiteWith (s : Set V) (s : Set V)ᶜ} :=
    { toFun p := ⟨({v | p.2 v = true} : Finset V), p.1, disjoint_compl_right, fun v w h ↦ by
        have := p.2.valid h
        cases hv : p.2 v <;> cases hw : p.2 w <;> simp_all⟩
      invFun q := ⟨q.2.val, Coloring.mk (fun v ↦ decide (v ∈ q.1)) fun h ↦ by
        have := q.2.property.mem_of_adj h
        simp only [mem_coe, Set.mem_compl_iff] at this
        grind⟩
      left_inv p := by
        refine Sigma.ext rfl (heq_of_eq (DFunLike.ext _ _ fun v ↦ ?_))
        simp [Coloring.mk]
      right_inv q := by
        refine Sigma.subtype_ext ?_ rfl
        ext v
        simp [Coloring.mk] }
  have hcard (s : Finset V) : Nat.card {G : SimpleGraph V //
      G.IsBipartiteWith (s : Set V) (s : Set V)ᶜ} = 2 ^ (#s * (Nat.card V - #s)) := by
    rw [natCard_isBipartiteWith disjoint_compl_right, Set.ncard_compl, Set.ncard_coe_finset]
  rw [Nat.card_congr e, Nat.card_sigma, sum_congr rfl fun s _ ↦ hcard s, ← powerset_univ,
    sum_powerset_apply_card (fun k ↦ 2 ^ (k * (Nat.card V - k))), card_univ,
    Nat.card_eq_fintype_card]
  simp only [smul_eq_mul]

/-! ### Colourable graphs with a set that no edge leaves -/

/-- The number of `k`-colourable graphs on a finite vertex type depends only on its size. -/
theorem natCard_colorable_eq_natCard_fin (V : Type*) [Finite V] (k : ℕ) :
    Nat.card {G : SimpleGraph V // G.Colorable k} =
      Nat.card {G : SimpleGraph (Fin (Nat.card V)) // G.Colorable k} := by
  refine Nat.card_congr ((Finite.equivFin V).simpleGraph.subtypeEquiv fun G ↦ ?_)
  let e := Iso.comap (Finite.equivFin V).symm G
  rw [Equiv.simpleGraph_apply]
  exact ⟨fun hG ↦ hG.of_hom e.toHom, fun hG ↦ hG.of_hom e.symm.toHom⟩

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

/-- **Counting two-colourable graphs.** Let `β m` be the number of two-colourable graphs on `m`
labelled vertices. Then `∑ⱼ (n choose j) β j β (n - j) = ∑ₖ (n choose k) 2 ^ (k (n - k))`. -/
theorem sum_choose_mul_natCard_colorable_two (n : ℕ) :
    ∑ j ∈ range (n + 1), n.choose j *
        (Nat.card {G : SimpleGraph (Fin j) // G.Colorable 2} *
          Nat.card {G : SimpleGraph (Fin (n - j)) // G.Colorable 2}) =
      ∑ k ∈ range (n + 1), n.choose k * 2 ^ (k * (n - k)) := by
  have h₁ := natCard_sigma_colorable_set (Fin n) 2
  have h₂ := natCard_sigma_coloring_bool (Fin n)
  rw [Nat.card_fin] at h₁ h₂
  rw [← h₁, ← h₂]
  -- Fix a two-colouring of each two-colourable graph; a graph without one does not contribute.
  let c₀ (G : {G : SimpleGraph (Fin n) // G.Colorable 2}) : G.val.Coloring Bool :=
    G.val.recolorOfEquiv finTwoEquiv G.property.some
  refine Nat.card_congr <| (Equiv.sigmaCongrRight fun G ↦ (c₀ G).agreementEquiv.symm).trans ?_
  exact
    { toFun p := ⟨p.1.val, p.2⟩
      invFun p := ⟨⟨p.1, ⟨p.1.recolorOfEquiv finTwoEquiv.symm p.2⟩⟩, p.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }

end SimpleGraph
