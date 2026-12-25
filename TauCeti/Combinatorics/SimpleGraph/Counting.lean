/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Perm
import TauCeti.Combinatorics.SimpleGraph.Subgraph

/-!
# Counting graph homomorphisms

Cardinality bounds for homomorphisms and injective homomorphisms between finite simple graphs.
These compare graph homomorphism counts with all vertex maps and embeddings, enabling the
normalization and estimates used for finite homomorphism densities.
The cardinality bounds and the counts out of the edgeless graph and into the complete graph use
`Nat.card` and need only `Finite` vertex types, without chosen enumerations. The sum, labelled
copy count, clique and edge formulas use `Fintype` as required by their right-hand sides.

## Main results

* `SimpleGraph.card_hom_le` bounds homomorphisms by all vertex maps.
* `SimpleGraph.card_injective_hom_eq_card_injective_adjPreservingMaps` counts injective
  homomorphisms by the injective adjacency-preserving vertex maps.
* `SimpleGraph.card_injective_hom_le` bounds injective homomorphisms by vertex embeddings.
* `SimpleGraph.card_injective_hom_eq_sum_map_le` counts injective homomorphisms by the vertex
  embeddings whose mapped graph lies below the target.
* `SimpleGraph.card_hom_eq_card_adjPreservingMaps` and
  `SimpleGraph.card_hom_eq_card_filter_adjPreserving` count homomorphisms by the
  adjacency-preserving vertex maps (as a subtype, and as a filtered finset when `V → W` is a
  `Fintype`).
* `SimpleGraph.card_injective_hom_eq_labelledCopyCount` identifies the number of injective
  homomorphisms with Mathlib's `SimpleGraph.labelledCopyCount`, so injective homomorphism counts
  and labelled copy counts are one counting convention, not two.

The extreme patterns and hosts are counted exactly. Every vertex map out of the edgeless graph is a
homomorphism, and every vertex embedding into the complete graph is one. A homomorphism out of the
complete graph on `V` is injective, and its image is a `card V`-clique; each clique arises from
`(card V)!` such maps. For the edge `K₂` these maps are the darts of the host.

* `SimpleGraph.card_bot_hom` counts the homomorphisms out of the edgeless graph.
* `SimpleGraph.labelledCopyCount_bot` counts the labelled copies of the edgeless graph by the
  falling factorial.
* `SimpleGraph.card_injective_hom_top` counts the injective homomorphisms into the complete graph.
* `SimpleGraph.card_injective_top_hom` identifies the injective homomorphisms out of the complete
  graph with all of them.
* `SimpleGraph.labelledCopyCount_top` and `SimpleGraph.card_top_hom` count the copies of, and the
  homomorphisms from, a complete graph by the cliques of the host.
* `SimpleGraph.card_top_fin_two_hom` counts the homomorphisms from `K₂` by the edges of the host.
* `SimpleGraph.topFinThreeHomEquiv` identifies the homomorphisms from `K₃` with the ordered
  triangles `x ~ y ~ z ~ x` of the host, and `SimpleGraph.card_adj_triples` counts these as six
  times the triangles.

Both copy counts depend only on the host up to isomorphism, and the copies inside an induced
subgraph `G.induce s` are the copies in `G` whose vertices lie in `s`.

* `SimpleGraph.Iso.labelledCopyCount_eq` and `SimpleGraph.Iso.copyCount_eq`: isomorphic hosts
  contain equally many labelled and unlabelled copies of a graph.
* `SimpleGraph.labelledCopyCount_induce`: the labelled copies of `F` in `G.induce s` are counted
  by the copies of `F` in `G` with range in `s`.
* `SimpleGraph.copyCount_induce`: the unlabelled copies of `F` in `G.induce s` are counted by the
  subgraphs of `G` isomorphic to `F` with vertex set in `s`.

On a single finite vertex type, an injective self-map is a permutation, so a copy of `F` in `H` is a
permutation `σ` with `F ≤ H.comap σ`; when `H` has no more edges than `F`, it is an isomorphism.

* `SimpleGraph.labelledCopyCount_eq_natCard_perm`: the labelled copies of `F` in `H` are counted by
  the permutations `σ` with `F ≤ H.comap σ`.
* `SimpleGraph.labelledCopyCount_eq_natCard_iso` and `SimpleGraph.labelledCopyCount_self`: if `H`
  has at most as many edges as `G`, the labelled copies of `G` in `H` are the isomorphisms
  `G ≃g H`; in particular those of `G` in itself are its automorphisms.
* `SimpleGraph.natCard_iso_self_pos`: a graph on a finite vertex type has an automorphism.

The bijections `V ≃ W` relabel a graph `G` on `V` as the graphs on `W` isomorphic to `G`, and each
of these arises once for every automorphism of `G`.

* `SimpleGraph.natCard_nonempty_iso_mul_natCard_iso_self`: the number of graphs on `W` isomorphic to
  `G`, times the number of automorphisms of `G`, is the number of bijections `V ≃ W`.
-/

public section

open Finset

namespace SimpleGraph

variable {V W : Type*}

/-- Homomorphisms and adjacency-preserving vertex maps are counted alike. -/
theorem card_hom_eq_card_adjPreservingMaps (F : SimpleGraph V) (G : SimpleGraph W) :
    Nat.card (F →g G) = Nat.card {ψ : V → W // ∀ a b, F.Adj a b → G.Adj (ψ a) (ψ b)} :=
  Nat.card_congr
    { toFun := fun φ => ⟨⇑φ, fun _ _ h => φ.map_rel h⟩
      invFun := fun ψ => ⟨ψ.val, fun {_ _} h => ψ.property _ _ h⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Homomorphisms between graphs with finitely many vertex maps are counted by the filtered finset
of adjacency-preserving vertex maps. -/
theorem card_hom_eq_card_filter_adjPreserving [Fintype (V → W)] (F : SimpleGraph V)
    (G : SimpleGraph W) [DecidablePred fun ψ : V → W => ∀ a b, F.Adj a b → G.Adj (ψ a) (ψ b)] :
    Nat.card (F →g G) =
      #(univ.filter fun ψ : V → W => ∀ a b, F.Adj a b → G.Adj (ψ a) (ψ b)) := by
  rw [card_hom_eq_card_adjPreservingMaps, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Injective homomorphisms and injective adjacency-preserving vertex maps are counted alike. -/
theorem card_injective_hom_eq_card_injective_adjPreservingMaps (F : SimpleGraph V)
    (G : SimpleGraph W) :
    Nat.card {φ : F →g G // Function.Injective φ} =
      Nat.card {ψ : V → W // Function.Injective ψ ∧ ∀ a b, F.Adj a b → G.Adj (ψ a) (ψ b)} :=
  Nat.card_congr
    { toFun := fun φ => ⟨φ.val, φ.property, fun _ _ h => φ.val.map_rel h⟩
      invFun := fun ψ => ⟨⟨ψ.val, fun {_ _} h => ψ.property.2 _ _ h⟩, ψ.property.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Every homomorphism out of a complete graph is injective, so the injective homomorphisms from
the complete graph on `V` are all of them. -/
theorem card_injective_top_hom (G : SimpleGraph W) :
    Nat.card {φ : (⊤ : SimpleGraph V) →g G // Function.Injective φ} =
      Nat.card ((⊤ : SimpleGraph V) →g G) :=
  Nat.card_congr (Equiv.subtypeUnivEquiv Hom.injective_of_top_hom)

section Finite

variable [Finite V]

/-- Homomorphisms out of the edgeless graph are all vertex maps. -/
theorem card_bot_hom (G : SimpleGraph W) :
    Nat.card ((⊥ : SimpleGraph V) →g G) = Nat.card W ^ Nat.card V := by
  rw [card_hom_eq_card_adjPreservingMaps,
    Nat.card_congr (Equiv.subtypeUnivEquiv fun _ _ _ h => h.elim), Nat.card_fun]

variable [Finite W]

/-- The number of homomorphisms from `F` to `G` is bounded by the number of vertex maps. -/
theorem card_hom_le (F : SimpleGraph V) (G : SimpleGraph W) :
    Nat.card (F →g G) ≤ Nat.card W ^ Nat.card V :=
  (Nat.card_le_card_of_injective _ DFunLike.coe_injective).trans_eq Nat.card_fun

/-- Injective homomorphisms into the complete graph are all vertex embeddings, counted by the
falling factorial. -/
theorem card_injective_hom_top (F : SimpleGraph V) :
    Nat.card {φ : F →g (⊤ : SimpleGraph W) // Function.Injective φ} =
      (Nat.card W).descFactorial (Nat.card V) := by
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite W
  calc Nat.card {φ : F →g (⊤ : SimpleGraph W) // Function.Injective φ} = Nat.card (V ↪ W) :=
        Nat.card_congr
          { toFun := fun φ => ⟨φ.val, φ.property⟩
            invFun := fun f => ⟨⟨f, fun {_ _} h => f.injective.ne h.ne⟩, f.injective⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
    _ = (Nat.card W).descFactorial (Nat.card V) := by
        simp only [Nat.card_eq_fintype_card, Fintype.card_embedding_eq]

/-- The number of injective homomorphisms from `F` to `G` is bounded by the number of embeddings
of the vertex types. -/
theorem card_injective_hom_le (F : SimpleGraph V) (G : SimpleGraph W) :
    Nat.card {φ : F →g G // Function.Injective φ}
      ≤ (Nat.card W).descFactorial (Nat.card V) :=
  (Nat.card_le_card_of_injective (fun φ => ⟨(Hom.ofLE le_top).comp φ.val, φ.property⟩)
    fun _ _ h => Subtype.ext <| RelHom.ext fun x => congrArg (fun ψ => ψ.val x) h).trans_eq
    (card_injective_hom_top F)

end Finite

variable [Fintype V] [Fintype W]

/-- The number of injective homomorphisms from `F` to `G` is Mathlib's labelled copy count.

`SimpleGraph.Copy F G` is definitionally an injective homomorphism, so this is an equivalence of
subtypes. Mathlib takes the host graph first: `G.labelledCopyCount F` counts copies of `F` inside
`G`.

Deliberately not `@[simp]`: the left-hand side is not in simp normal form, since `Nat.card` of a
`Fintype` rewrites to `Fintype.card`. -/
theorem card_injective_hom_eq_labelledCopyCount (F : SimpleGraph V) (G : SimpleGraph W) :
    Nat.card {φ : F →g G // Function.Injective φ} = G.labelledCopyCount F := by
  -- `labelledCopyCount` is defined by `classical exact Fintype.card (Copy H G)`, so unfolding it
  -- exposes a `Fintype (Copy F G)` that only `classical` provides.
  classical
  rw [labelledCopyCount, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr
    { toFun := fun φ => ⟨φ.val, φ.property⟩
      invFun := fun c => ⟨c.toHom, c.injective'⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

open Classical in
/-- Injective graph homomorphisms are counted by the vertex embeddings whose mapped graph lies
below the host graph. -/
theorem card_injective_hom_eq_sum_map_le (F : SimpleGraph V) (G : SimpleGraph W) :
    Nat.card {φ : F →g G // Function.Injective φ} =
      ∑ f : V ↪ W, if F.map f ≤ G then 1 else 0 := by
  let e : {φ : F →g G // Function.Injective φ} ≃ {f : V ↪ W // F.map f ≤ G} :=
    { toFun := fun φ =>
        ⟨⟨φ.val, φ.property⟩, map_le_iff_le_comap.2 fun {_ _} hab => φ.val.map_rel hab⟩
      invFun := fun f =>
        ⟨⟨f.val, fun {_ _} hab => map_le_iff_le_comap.1 f.property hab⟩, f.val.injective⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]

/-- Every vertex embedding is a labelled copy of the edgeless graph, so a graph on `W` contains
`(card W).descFactorial (card V)` labelled copies of the edgeless graph on `V`. -/
@[simp]
theorem labelledCopyCount_bot (G : SimpleGraph W) :
    G.labelledCopyCount (⊥ : SimpleGraph V) = (Fintype.card W).descFactorial (Fintype.card V) := by
  classical
  rw [← card_injective_hom_eq_labelledCopyCount, card_injective_hom_eq_sum_map_le]
  simp [Fintype.card_embedding_eq]

/-! ### Complete patterns -/

section Clique

variable [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]

/-- The labelled copies of the complete graph on `V` in `G` are the orderings of the
`card V`-cliques of `G` by `V`, so there are `(card V)!` of them for each clique. -/
theorem labelledCopyCount_top :
    G.labelledCopyCount (⊤ : SimpleGraph V) =
      (Fintype.card V).factorial * #(G.cliqueFinset (Fintype.card V)) := by
  classical
  -- Sort the copies by their vertex sets, which are the `card V`-cliques of `G`.
  let f (c : Copy (⊤ : SimpleGraph V) G) : G.cliqueFinset (Fintype.card V) :=
    ⟨Finset.univ.map c.toEmbedding, G.mem_cliqueFinset_iff.2 (isNClique_map_copy_top c)⟩
  -- The copies with vertex set `S` are the bijections from `V` onto `S`.
  have hfib (S : G.cliqueFinset (Fintype.card V)) : {c // f c = S} ≃ (V ≃ S.val) :=
    { toFun := fun c =>
        have hc : (f c.val).val = S.val := congrArg Subtype.val c.property
        Equiv.ofBijective
          (fun v => ⟨c.val v, by rw [← hc]; exact Finset.mem_map_of_mem _ (Finset.mem_univ v)⟩)
          ⟨fun v w h => c.val.injective (congrArg Subtype.val h), fun x => by
            obtain ⟨v, -, hv⟩ := Finset.mem_map.1 (by rw [hc]; exact x.property : x.val ∈
                (f c.val).val)
            exact ⟨v, Subtype.ext hv⟩⟩
      invFun := fun e => ⟨⟨⟨fun v => (e v).val, fun {v w} hvw =>
          (G.isClique_iff.1 (G.mem_cliqueFinset_iff.1 S.property).isClique) (e v).property
              (e w).property
            fun h => hvw.ne (e.injective (Subtype.ext h))⟩,
          fun v w h => e.injective (Subtype.ext h)⟩, Subtype.ext <| Finset.ext fun x =>
            ⟨fun hx => by
              obtain ⟨v, -, rfl⟩ := Finset.mem_map.1 hx
              exact (e v).property,
            fun hx => Finset.mem_map.2 ⟨e.symm ⟨x, hx⟩, Finset.mem_univ _,
              congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)⟩⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => Equiv.ext fun _ => rfl }
  have hcard (S : G.cliqueFinset (Fintype.card V)) :
      Nat.card {c // f c = S} = (Fintype.card V).factorial := by
    have hS : Fintype.card V = Fintype.card S.val := by
      rw [Fintype.card_coe, (G.mem_cliqueFinset_iff.1 S.property).card_eq]
    rw [Nat.card_congr (hfib S), Nat.card_eq_fintype_card,
      Fintype.card_equiv (Fintype.equivOfCardEq hS)]
  have key : Nat.card (Copy (⊤ : SimpleGraph V) G) =
      (Fintype.card V).factorial * #(G.cliqueFinset (Fintype.card V)) := by
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma]
    simp only [hcard, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul, mul_comm]
  rw [labelledCopyCount, Fintype.card_eq_nat_card, key]

/-- Every homomorphism out of a complete graph is injective, so the homomorphisms from the complete
graph on `V` to `G` are again counted by `(card V)!` orderings of each `card V`-clique of `G`. -/
theorem card_top_hom :
    Nat.card ((⊤ : SimpleGraph V) →g G) =
      (Fintype.card V).factorial * #(G.cliqueFinset (Fintype.card V)) := by
  rw [← card_injective_top_hom, card_injective_hom_eq_labelledCopyCount, labelledCopyCount_top]

end Clique

/-- The homomorphisms from `K₂` to `G` are the darts of `G`, twice as many as its edges. -/
theorem card_top_fin_two_hom (G : SimpleGraph W) [DecidableRel G.Adj] :
    Nat.card ((⊤ : SimpleGraph (Fin 2)) →g G) = 2 * #G.edgeFinset := by
  rw [← dart_card_eq_twice_card_edges, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr
    { toFun := fun φ => ⟨(φ 0, φ 1), φ.map_rel (by decide)⟩
      invFun := fun d => ⟨![d.fst, d.snd], fun {i j} h => ?_⟩
      left_inv := fun φ => ?_
      right_inv := fun _ => rfl }
  · fin_cases i <;> fin_cases j
    exacts [(h rfl).elim, d.adj, d.adj.symm, (h rfl).elim]
  · ext i
    fin_cases i <;> rfl

omit [Fintype W] in
/-- The homomorphisms from `K₃` to `G` are the ordered triangles of `G`: the triples
`x ~ y ~ z ~ x`, read off as the images of `0`, `1` and `2`. -/
def topFinThreeHomEquiv (G : SimpleGraph W) :
    ((⊤ : SimpleGraph (Fin 3)) →g G) ≃
      {p : W × W × W // G.Adj p.1 p.2.1 ∧ G.Adj p.2.1 p.2.2 ∧ G.Adj p.2.2 p.1} where
  toFun φ := ⟨(φ 0, φ 1, φ 2), φ.map_rel (by decide), φ.map_rel (by decide),
    φ.map_rel (by decide)⟩
  invFun p := ⟨![p.val.1, p.val.2.1, p.val.2.2], fun {i j} h => by
    obtain ⟨h₁, h₂, h₃⟩ := p.property
    fin_cases i <;> fin_cases j <;> simp_all [adj_comm]⟩
  left_inv φ := by
    ext i
    fin_cases i <;> simp
  right_inv p := by simp

omit [Fintype W] in
/-- `topFinThreeHomEquiv` sends a homomorphism to its images of `0`, `1` and `2`. -/
@[simp]
theorem topFinThreeHomEquiv_apply_coe (G : SimpleGraph W) (φ : (⊤ : SimpleGraph (Fin 3)) →g G) :
    (G.topFinThreeHomEquiv φ : W × W × W) = (φ 0, φ 1, φ 2) := by
  simp [topFinThreeHomEquiv]

omit [Fintype W] in
/-- The inverse of `topFinThreeHomEquiv` sends `0`, `1` and `2` to the entries of the triple. -/
@[simp]
theorem topFinThreeHomEquiv_symm_apply_apply (G : SimpleGraph W)
    (p : {p : W × W × W // G.Adj p.1 p.2.1 ∧ G.Adj p.2.1 p.2.2 ∧ G.Adj p.2.2 p.1}) :
    ⇑(G.topFinThreeHomEquiv.symm p) = ![p.val.1, p.val.2.1, p.val.2.2] := by
  simp [topFinThreeHomEquiv]

/-- The ordered triangles `x ~ y ~ z ~ x` of `G` number six times its triangles: each triangle
is traversed from `3` starting vertices in `2` directions. -/
theorem card_adj_triples [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj] :
    Fintype.card {p : W × W × W // G.Adj p.1 p.2.1 ∧ G.Adj p.2.1 p.2.2 ∧ G.Adj p.2.2 p.1} =
      6 * #(G.cliqueFinset 3) := by
  rw [← Nat.card_eq_fintype_card, ← Nat.card_congr G.topFinThreeHomEquiv, card_top_hom,
    Fintype.card_fin]
  simp [Nat.factorial]

/-! ### Copies in isomorphic hosts and in induced subgraphs -/

section Host

variable {X : Type*} {G : SimpleGraph W} {G' : SimpleGraph X}

/-- Isomorphic host graphs contain equally many labelled copies of `F`. -/
theorem Iso.labelledCopyCount_eq [Fintype X] (e : G ≃g G') (F : SimpleGraph V) :
    G.labelledCopyCount F = G'.labelledCopyCount F := by
  classical
  rw [labelledCopyCount, labelledCopyCount]
  exact Fintype.card_congr
    { toFun := e.toCopy.comp
      invFun := e.symm.toCopy.comp
      left_inv := fun f => by ext; simp
      right_inv := fun f => by ext; simp }

omit [Fintype V] in
/-- Isomorphic host graphs contain equally many unlabelled copies of `F`, that is, subgraphs
isomorphic to `F`: an isomorphism of hosts carries the subgraphs of one onto those of the other. -/
theorem Iso.copyCount_eq [Fintype X] (e : G ≃g G') (F : SimpleGraph V) :
    G.copyCount F = G'.copyCount F := by
  classical
  rw [copyCount, copyCount]
  exact Fintype.card_congr
    { toFun := fun A =>
        ⟨A.val.map e.toHom, A.property.map (·.trans (e.toCopy.isoSubgraphMap A.val))⟩
      invFun := fun A =>
        ⟨A.val.map e.symm.toHom, A.property.map (·.trans (e.symm.toCopy.isoSubgraphMap A.val))⟩
      left_inv := fun A => Subtype.ext <| by simp [← Subgraph.map_comp]
      right_inv := fun A => Subtype.ext <| by simp [← Subgraph.map_comp] }

omit [Fintype W] in
/-- The labelled copies of `F` in the induced subgraph `G.induce s` are the copies of `F` in `G`
whose range lies in `s`, composed with the inclusion of `G.induce s`. -/
theorem labelledCopyCount_induce (G : SimpleGraph W) (s : Set W) [Fintype s]
    (F : SimpleGraph V) :
    (G.induce s).labelledCopyCount F = Nat.card {f : F.Copy G // Set.range f ⊆ s} := by
  rw [labelledCopyCount, Fintype.card_eq_nat_card]
  exact Nat.card_congr
    { toFun := fun f => ⟨(Copy.induce G s).comp f, by rintro _ ⟨a, rfl⟩; exact (f a).property⟩
      invFun := fun f =>
        ⟨⟨fun a => ⟨f.val a, f.property ⟨a, rfl⟩⟩, fun h => f.val.toHom.map_adj h⟩,
          fun _ _ h => f.val.injective (congrArg Subtype.val h)⟩
      left_inv := fun _ => by ext; simp [Copy.induce]
      -- Pointwise, the copy built by `invFun` sends `a` to `⟨f a, _⟩` by construction.
      right_inv := fun _ => Subtype.ext <| by ext; rfl }

omit [Fintype V] [Fintype W] in
/-- The unlabelled copies of `F` in the induced subgraph `G.induce s` are the subgraphs of `G`
isomorphic to `F` whose vertex set lies in `s`, through `SimpleGraph.subgraphInduceEquiv`. -/
theorem copyCount_induce (G : SimpleGraph W) (s : Set W) [Fintype s] (F : SimpleGraph V) :
    (G.induce s).copyCount F = Nat.card {A : F.UnlabeledCopy G // A.val.verts ⊆ s} := by
  rw [copyCount, Fintype.card_eq_nat_card]
  have hiff (M : (G.induce s).Subgraph) :
      Nonempty (F ≃g M.coe) ↔ Nonempty (F ≃g (G.subgraphInduceEquiv s M).val.coe) := by
    rw [subgraphInduceEquiv_apply_coe]
    -- `Embedding.toCopy` is an abbreviation, so `e.toCopy.toHom` is reducibly `e.toHom`.
    let ι := (Embedding.induce (G := G) s).toCopy.isoSubgraphMap M
    exact ⟨fun ⟨i⟩ => ⟨i.trans ι⟩, fun ⟨i⟩ => ⟨i.trans ι.symm⟩⟩
  exact Nat.card_congr <| ((G.subgraphInduceEquiv s).subtypeEquiv hiff).trans <|
    (Equiv.subtypeSubtypeEquivSubtypeInter _ _).trans <|
      (Equiv.subtypeEquivRight fun _ => and_comm).trans
        (Equiv.subtypeSubtypeEquivSubtypeInter _ _).symm

end Host

/-! ### Copies on the same vertex type -/

section SameVertices

omit [Fintype W] in
/-- The labelled copies of a graph `F` in a graph `H` on the same finite vertex type are counted
by the permutations `σ` of the vertices with `F ≤ H.comap σ`: an injective self-map of a finite
type is a bijection. -/
theorem labelledCopyCount_eq_natCard_perm (F H : SimpleGraph V) :
    H.labelledCopyCount F = Nat.card {σ : Equiv.Perm V // F ≤ H.comap σ} := by
  rw [labelledCopyCount, Fintype.card_eq_nat_card]
  exact Nat.card_congr
    { toFun := fun f => ⟨.ofBijective f (Finite.injective_iff_bijective.1 f.injective),
        fun _ _ h => f.toHom.map_adj h⟩
      invFun := fun σ => ⟨⟨σ.val, fun h => σ.property h⟩, σ.val.injective⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => Subtype.ext <| Equiv.ext fun _ => rfl }

omit [Fintype W] in
/-- If a graph `H` on the same finite vertex type as `G` has at most as many edges as `G`, then the
labelled copies of `G` in `H` are the isomorphisms from `G` to `H`: a copy maps the edges of `G`
injectively into those of `H`, hence onto them. -/
theorem labelledCopyCount_eq_natCard_iso {G H : SimpleGraph V}
    (h : H.edgeSet.ncard ≤ G.edgeSet.ncard) : H.labelledCopyCount G = Nat.card (G ≃g H) := by
  rw [labelledCopyCount_eq_natCard_perm]
  -- A permutation `σ` with `G ≤ H.comap σ` has `G = H.comap σ`, as `H.comap σ ≃g H`.
  have heq {σ : Equiv.Perm V} (hσ : G ≤ H.comap σ) : G = H.comap σ :=
    edgeSet_inj.1 <| Set.eq_of_subset_of_ncard_le (edgeSet_subset_edgeSet.2 hσ)
      ((Set.ncard_congr' (Iso.comap σ H).mapEdgeSet).trans_le h)
  exact Nat.card_congr
    { toFun := fun σ => ⟨σ.val, fun {a b} => by conv_rhs => rw [heq σ.property, comap_adj]⟩
      invFun := fun i => ⟨i.toEquiv, fun a b hab => by simpa using i.map_adj_iff.2 hab⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

omit [Fintype W] in
/-- The labelled copies of a graph on a finite vertex type in itself are its automorphisms. -/
@[simp]
theorem labelledCopyCount_self (G : SimpleGraph V) : G.labelledCopyCount G = Nat.card (G ≃g G) :=
  labelledCopyCount_eq_natCard_iso le_rfl

omit [Fintype V] [Fintype W] in
/-- A graph on a finite vertex type has at least one automorphism, the identity. -/
theorem natCard_iso_self_pos [Finite V] (G : SimpleGraph V) : 0 < Nat.card (G ≃g G) :=
  have := Fintype.ofFinite V
  labelledCopyCount_self G ▸ labelledCopyCount_pos.2 .rfl

end SameVertices

/-! ### Labelled graphs isomorphic to a given graph -/

omit [Fintype V] [Fintype W] in
/-- **Counting the labellings of a graph.** The number of graphs on `W` isomorphic to a graph `G` on
`V`, times the number of automorphisms of `G`, is the number of bijections `V ≃ W`. No finiteness is
assumed: `Nat.card` is `0` on infinite types. -/
theorem natCard_nonempty_iso_mul_natCard_iso_self (G : SimpleGraph V) :
    Nat.card {H : SimpleGraph W // Nonempty (G ≃g H)} * Nat.card (G ≃g G) = Nat.card (V ≃ W) := by
  -- the bijection `e` relabels `G` as the graph `G.comap e.symm`
  let relabel (e : V ≃ W) : {H : SimpleGraph W // Nonempty (G ≃g H)} :=
    ⟨G.comap e.symm, ⟨(Iso.comap e.symm G).symm⟩⟩
  -- the bijections that relabel `G` as `H` are the isomorphisms `G ≃g H`
  let fiberEquiv (H : {H : SimpleGraph W // Nonempty (G ≃g H)}) :
      {e : V ≃ W // relabel e = H} ≃ (G ≃g H.val) :=
    { toFun := fun e => ⟨e.val, by simp [← e.property, relabel]⟩
      invFun := fun f => ⟨f.toEquiv, Subtype.ext <| by
        ext x y
        obtain ⟨a, rfl⟩ := f.toEquiv.surjective x
        obtain ⟨b, rfl⟩ := f.toEquiv.surjective y
        simp only [relabel, comap_adj, Equiv.symm_apply_apply]
        exact f.map_adj_iff.symm⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Nat.card_prod]
  exact Nat.card_congr <| (Equiv.sigmaEquivProd _ _).symm.trans <|
    (Equiv.sigmaCongrRight fun H =>
      (fiberEquiv H).trans (RelIso.relIsoCongr (.refl _) H.property.some.symm)).symm.trans
      (Equiv.sigmaFiberEquiv relabel)

end SimpleGraph
