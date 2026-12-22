/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Perfect.Basic

import Mathlib.Tactic.TFAE
import TauCeti.Combinatorics.SimpleGraph.Clique.Basic
import TauCeti.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# Independent sets meeting every maximum clique

A finite graph is perfect exactly when each of its nonempty induced subgraphs has an independent
set that meets every maximum clique of that subgraph, and then such an independent set can be
chosen through any given vertex (`SimpleGraph.isPerfect_tfae_exists_isIndepSet`).

In one direction, a colour class of a colouring of `G` with `ω(G)` colours meets every clique with
`ω(G)` vertices, since such a clique uses every colour. In the other, deleting an independent set
that meets every maximum clique lowers the clique number, and induction on the clique number
colours each finite induced subgraph with as many colours as its clique number.

Here a maximum clique of the subgraph `G[s]` induced on a set `s` is a clique `K ⊆ s` of `G` with
`ω(G[s])` vertices, and an independent set of `G[s]` is an independent set `S ⊆ s` of `G`, so that
the statements are about sets of vertices of `G`. This is the form in which the result is applied
to induced subgraphs of a graph that is not itself perfect, as in Chvátal's star cutset lemma for
minimal imperfect graphs.

## Main results

* `SimpleGraph.Colorable.exists_isIndepSet_forall_isNClique_cliqueNum_not_disjoint`: if `G` can be
  coloured with `ω(G)` colours, then every vertex lies in an independent set meeting every clique
  with `ω(G)` vertices.
* `SimpleGraph.Colorable.exists_isIndepSet_subset_forall_isNClique_cliqueNum_not_disjoint`: the
  same for the subgraph induced on a set of vertices, stated with sets of vertices of `G`.
* `SimpleGraph.isPerfect_of_forall_exists_isIndepSet`: if for every nonempty finite set `s` of
  vertices some independent set meets every maximum clique of `G[s]`, then `G` is perfect.
* `SimpleGraph.isPerfect_tfae_exists_isIndepSet`: for a finite graph, perfection, the existence of
  such independent sets through every vertex of every induced subgraph, and their existence in
  every nonempty induced subgraph are equivalent.

## References

* N. Trotignon, *Perfect graphs: a survey*, arXiv:1301.5149, 2013, Lemma 2.1 and its proof.
-/

public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- If a graph can be coloured with as many colours as its clique number `ω(G)`, then every vertex
lies in an independent set that meets every clique with `ω(G)` vertices: its colour class in such
a colouring. -/
theorem Colorable.exists_isIndepSet_forall_isNClique_cliqueNum_not_disjoint
    (h : G.Colorable G.cliqueNum) (v : V) : ∃ S : Set V, v ∈ S ∧ G.IsIndepSet S ∧
      ∀ K : Finset V, G.IsNClique G.cliqueNum K → ¬Disjoint (K : Set V) S := by
  obtain ⟨C⟩ := h
  refine ⟨C.colorClass (C v), C.mem_colorClass v, C.isIndepSet_colorClass _, fun K hK ↦ ?_⟩
  -- a clique with `ω(G)` vertices uses every colour, in particular the colour of `v`
  obtain ⟨w, hw, hwv⟩ := C.surjOn_of_card_le_isClique hK.isClique
    (by rw [hK.card_eq, Fintype.card_fin]) (Set.mem_univ (C v))
  exact Set.not_disjoint_iff.2 ⟨w, hw, hwv⟩

/-- If the subgraph `G[s]` induced on a set `s` can be coloured with as many colours as its clique
number, then every vertex `v ∈ s` lies in an independent set `S ⊆ s` that meets every clique
`K ⊆ s` with `ω(G[s])` vertices. -/
theorem Colorable.exists_isIndepSet_subset_forall_isNClique_cliqueNum_not_disjoint {s : Set V}
    (h : (G.induce s).Colorable (G.induce s).cliqueNum) {v : V} (hv : v ∈ s) :
    ∃ S ⊆ s, v ∈ S ∧ G.IsIndepSet S ∧ ∀ K : Finset V, (K : Set V) ⊆ s →
      G.IsNClique (G.induce s).cliqueNum K → ¬Disjoint (K : Set V) S := by
  classical
  obtain ⟨S, hvS, hS, hK⟩ :=
    h.exists_isIndepSet_forall_isNClique_cliqueNum_not_disjoint ⟨v, hv⟩
  refine ⟨Subtype.val '' S, Subtype.coe_image_subset s S, ⟨_, hvS, rfl⟩,
    Set.Pairwise.image fun a ha b hb hab ↦ induce_adj.not.1 (hS ha hb hab),
    fun K hKs hKn ↦ ?_⟩
  -- `K` is a clique with `ω(G[s])` vertices of `G[s]`, so it meets `S`
  have hKn' : (G.induce s).IsNClique (G.induce s).cliqueNum (K.subtype (· ∈ s)) := by
    rwa [isNClique_induce_iff, Finset.subtype_map_of_mem fun x hx ↦ hKs hx]
  obtain ⟨w, hwK, hwS⟩ := Set.not_disjoint_iff.1 (hK _ hKn')
  exact Set.not_disjoint_iff.2 ⟨w, Finset.mem_subtype.1 hwK, w, hwS, rfl⟩

/-- If for every nonempty finite set `s` of vertices some independent set meets every clique
`K ⊆ s` with `ω(G[s])` vertices, then the subgraph induced on a finite set `s` with
`ω(G[s]) ≤ n` can be coloured with `n` colours. -/
private theorem colorable_induce_of_forall_exists_isIndepSet
    (h : ∀ s : Set V, s.Finite → s.Nonempty → ∃ S, G.IsIndepSet S ∧
      ∀ K : Finset V, (K : Set V) ⊆ s → G.IsNClique (G.induce s).cliqueNum K →
        ¬Disjoint (K : Set V) S)
    {n : ℕ} {s : Set V} (hs : s.Finite) (hn : (G.induce s).cliqueNum ≤ n) :
    (G.induce s).Colorable n := by
  induction n generalizing s with
  | zero =>
    have := hs.to_subtype
    cases isEmpty_or_nonempty s
    · exact .of_isEmpty 0
    · exact absurd (Nat.le_zero.1 hn) (G.induce s).cliqueNum_ne_zero_of_finite
  | succ n ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · exact .of_isEmpty _
    have := hs.fintype
    obtain ⟨S, hS, hK⟩ := h s hs hne
    -- deleting `S` from `G[s]` leaves the subgraph induced on `t = s \ S`
    set t := s \ S
    have htf : t.Finite := hs.sdiff
    have := htf.to_subtype
    -- a clique of `G[t]` with `ω(G[t])` vertices is a clique of `G[s]` avoiding `S`, so it has
    -- fewer than `ω(G[s])` vertices
    have hlt : (G.induce t).cliqueNum < (G.induce s).cliqueNum := by
      obtain ⟨K, hK'⟩ := (G.induce t).exists_isNClique_cliqueNum
      rw [isNClique_induce_iff] at hK'
      have hKt := Finset.map_subtype_subset K
      have hle : (G.induce t).cliqueNum ≤ (G.induce s).cliqueNum :=
        Hom.cliqueNum_le (G.induceHomOfLE Set.sdiff_subset).toHom
          ⟨Fintype.card s + 1, cliqueFree_of_card_lt (Nat.lt_succ_self _)⟩
      refine hle.lt_of_ne fun heq ↦ hK _ (hKt.trans Set.sdiff_subset) (heq ▸ hK') ?_
      exact Set.disjoint_of_subset_left hKt Set.disjoint_sdiff_left
    -- colour `G[t]` with `n` colours by induction, and give `S` one more colour
    have hct := ih htf (Nat.le_of_lt_succ (hlt.trans_le hn))
    have hS' : (G.induce s).IsIndepSet {x | ↑x ∈ S} := fun a ha b hb hab ↦
      induce_adj.not.2 (hS ha hb (Subtype.coe_injective.ne hab))
    let g : (G.induce s).induce {x | ↑x ∈ S}ᶜ →g G.induce t :=
      { toFun x := ⟨x.val.val, x.val.property, x.property⟩
        map_rel' h := induce_adj.2 (induce_adj.1 (induce_adj.1 h)) }
    exact hS'.colorable_succ (hct.of_hom g)

/-- If for every nonempty finite set `s` of vertices some independent set meets every clique
`K ⊆ s` with `ω(G[s])` vertices, then `G` is perfect. Such an independent set may be replaced by
its intersection with `s`, which is an independent set of `G[s]` meeting every maximum clique of
`G[s]`. -/
theorem isPerfect_of_forall_exists_isIndepSet
    (h : ∀ s : Set V, s.Finite → s.Nonempty → ∃ S, G.IsIndepSet S ∧
      ∀ K : Finset V, (K : Set V) ⊆ s → G.IsNClique (G.induce s).cliqueNum K →
        ¬Disjoint (K : Set V) S) :
    G.IsPerfect :=
  isPerfect_iff_forall_colorable.2 fun s ↦
    colorable_induce_of_forall_exists_isIndepSet h s.finite_toSet le_rfl

/-- For a finite graph `G` the following are equivalent (Trotignon, Lemma 2.1):

1. `G` is perfect;
2. for every set `s` of vertices and every `v ∈ s`, some independent set `S ⊆ s` containing `v`
   meets every clique `K ⊆ s` with `ω(G[s])` vertices;
3. every nonempty set `s` of vertices contains an independent set that meets every clique
   `K ⊆ s` with `ω(G[s])` vertices. -/
theorem isPerfect_tfae_exists_isIndepSet [Finite V] : List.TFAE
    [G.IsPerfect,
      ∀ s : Set V, ∀ v ∈ s, ∃ S ⊆ s, v ∈ S ∧ G.IsIndepSet S ∧ ∀ K : Finset V,
        (K : Set V) ⊆ s → G.IsNClique (G.induce s).cliqueNum K → ¬Disjoint (K : Set V) S,
      ∀ s : Set V, s.Nonempty → ∃ S ⊆ s, G.IsIndepSet S ∧ ∀ K : Finset V,
        (K : Set V) ⊆ s → G.IsNClique (G.induce s).cliqueNum K → ¬Disjoint (K : Set V) S] := by
  tfae_have 1 → 2 := fun hG s _ hv ↦
    (hG.induce s).colorable_cliqueNum
      |>.exists_isIndepSet_subset_forall_isNClique_cliqueNum_not_disjoint hv
  tfae_have 2 → 3 := fun h s ⟨v, hv⟩ ↦ by
    obtain ⟨S, hSs, -, hS, hK⟩ := h s v hv
    exact ⟨S, hSs, hS, hK⟩
  tfae_have 3 → 1 := fun h ↦ isPerfect_of_forall_exists_isIndepSet fun s _ hs ↦ by
    obtain ⟨S, -, hS, hK⟩ := h s hs
    exact ⟨S, hS, hK⟩
  tfae_finish

end SimpleGraph
