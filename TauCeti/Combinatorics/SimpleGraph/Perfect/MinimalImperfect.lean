/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Perfect.Berge

import TauCeti.Combinatorics.SetFamily.SetPairs
import TauCeti.Combinatorics.SimpleGraph.Bipartite.InducedCycle
import TauCeti.Combinatorics.SimpleGraph.Clique.Basic
import TauCeti.Combinatorics.SimpleGraph.Coloring.Constructions
import TauCeti.Combinatorics.SimpleGraph.Maps
import TauCeti.Combinatorics.SimpleGraph.Perfect.Complement

/-!
# Minimal and minimum imperfect graphs

A graph is *minimal imperfect* (`SimpleGraph.IsMinimalImperfect`) when it is not perfect but all of
its proper induced subgraphs are. A graph is *minimum imperfect*
(`SimpleGraph.IsMinimumImperfect`) when it is a finite Berge graph that is not perfect, and every
Berge graph with fewer vertices is perfect. The first notion compares a graph with its own induced
subgraphs, the second with all graphs on fewer vertices: a smallest counterexample to the strong
perfect graph theorem is minimum imperfect, and the arguments that exclude decompositions from it
may compare it with graphs that are not induced subgraphs of it.

Every imperfect graph contains a finite minimal imperfect induced subgraph.
A minimal imperfect graph `G` is finite, and its chromatic number is one more than its clique
number `ω(G)`: deleting any nonempty set of vertices leaves a graph colourable with `ω(G)` colours,
while `G` itself is not. Two consequences are used throughout the theory of minimal imperfect
graphs. Every vertex has at least `ω(G)` neighbours, since otherwise a colour of an `ω(G)`-colouring
of the rest of the graph would be free for it; applied to the complement, which is minimal imperfect
by Lovász's perfect graph theorem, this gives `ω(G) + α(G) < |V|`, so that `G` has at least five
vertices. And for every nonempty independent set `S`, some clique of `G` with `ω(G)` vertices is
disjoint from `S`, since otherwise `S` could take a colour of its own.

A minimum imperfect graph is minimal imperfect, its complement is minimum imperfect, and one exists,
on some `Fin n`, as soon as some Berge graph is not perfect. Odd cycles on at least five vertices
are minimal imperfect, and are not Berge, so not minimum imperfect.

## Main definitions

* `SimpleGraph.IsMinimalImperfect G`: `G` is not perfect and its proper induced subgraphs are.
* `SimpleGraph.IsMinimumImperfect G`: `G` is a finite Berge graph that is not perfect, and every
  Berge graph on fewer vertices is perfect.

## Main results

* `SimpleGraph.IsMinimalImperfect.chromaticNumber_eq_cliqueNum_add_one`: `χ(G) = ω(G) + 1`.
* `SimpleGraph.IsMinimalImperfect.exists_isNClique_cliqueNum_disjoint`: some maximum clique avoids
  a given nonempty independent set.
* `SimpleGraph.IsMinimalImperfect.cliqueNum_le_degree`,
  `SimpleGraph.IsMinimalImperfect.five_le_natCard`: every vertex has at least `ω(G)` neighbours,
  and `G` has at least five vertices.
* `SimpleGraph.IsMinimalImperfect.not_neighborSet_subset`: no vertex is dominated by another one.
* `SimpleGraph.isPerfect_iff_of_natCard_le_five`,
  `SimpleGraph.colorable_compl_indepNum_iff_of_natCard_le_five`: among graphs on at most five
  vertices only the pentagon is imperfect, and only it needs more than `α(G)` covering cliques.
* `SimpleGraph.IsMinimalImperfect.indepNum_mul_cliqueNum_lt_natCard`: Gasparian's bound
  `α(G) · ω(G) < |V|`.
* `SimpleGraph.isMinimalImperfect_compl_iff`, `SimpleGraph.isMinimumImperfect_compl_iff`: both
  notions are invariant under complementation.
* `SimpleGraph.IsMinimumImperfect.isMinimalImperfect`: a minimum imperfect graph is minimal
  imperfect.
* `SimpleGraph.IsBerge.exists_isMinimumImperfect`: if a Berge graph is not perfect, then some graph
  on some `Fin n` is minimum imperfect.
* `SimpleGraph.isMinimalImperfect_cycleGraph_of_odd`: odd cycles on at least five vertices are
  minimal imperfect.
* `SimpleGraph.IsMinimalImperfect.exists_iso_cycleGraph_of_degree_eq_two`: a minimal imperfect
  graph with a vertex of degree two is an odd cycle on at least five vertices. This applies when
  one side of a 2-join is a path with an internal vertex and no attachments to its interior.

## References

* G. Cornuéjols, *The strong perfect graph conjecture*, §3, Corollary 3.3 (p. 552),
  for the application to 2-joins.
* M. Chudnovsky, N. Robertson, P. Seymour and R. Thomas, *The strong perfect graph theorem*,
  Annals of Mathematics 164 (2006), 51–229, p. 52, for minimum imperfect graphs.
* N. Trotignon, *Perfect graphs: a survey*, arXiv:1301.5149, 2013, for minimal imperfect
  graphs.
* G. S. Gasparian, *Minimal imperfect graphs: a simple approach*, Combinatorica **16** (1996),
  209–212, for `SimpleGraph.IsMinimalImperfect.indepNum_mul_cliqueNum_lt_natCard`.
-/

public section

namespace SimpleGraph

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-! ### Minimal imperfect graphs -/

/-- A graph is *minimal imperfect* when it is not perfect but every proper induced subgraph of it
is perfect. -/
structure IsMinimalImperfect (G : SimpleGraph V) : Prop where
  /-- A minimal imperfect graph is not perfect. -/
  not_isPerfect : ¬G.IsPerfect
  /-- Every proper induced subgraph of a minimal imperfect graph is perfect. -/
  isPerfect_induce ⦃s : Set V⦄ : s ≠ Set.univ → (G.induce s).IsPerfect

/-- A graph is minimal imperfect exactly when it is not perfect and deleting any one vertex leaves
a perfect graph. -/
theorem isMinimalImperfect_iff_forall_compl_singleton :
    G.IsMinimalImperfect ↔ ¬G.IsPerfect ∧ ∀ v, (G.induce {v}ᶜ).IsPerfect := by
  refine ⟨fun h ↦ ⟨h.not_isPerfect, fun v ↦ h.isPerfect_induce
    (Set.compl_ne_univ.2 (Set.singleton_nonempty v))⟩, fun ⟨hG, h⟩ ↦ ⟨hG, fun s hs ↦ ?_⟩⟩
  obtain ⟨v, hv⟩ := (Set.ne_univ_iff_exists_notMem s).1 hs
  exact (h v).of_isIndContained
    (G.induceHomOfLE (Set.subset_compl_singleton_iff.2 hv)).isIndContained

/-- Every imperfect graph contains a finite induced subgraph that is minimal imperfect. -/
theorem exists_finset_isMinimalImperfect_induce (hG : ¬G.IsPerfect) :
    ∃ s : Finset V, (G.induce (s : Set V)).IsMinimalImperfect := by
  classical
  obtain ⟨s, hs⟩ := exists_minimal_of_wellFoundedLT
    (fun s : Finset V ↦ ¬(G.induce (s : Set V)).IsPerfect)
    (exists_finset_not_isPerfect_induce hG)
  refine ⟨s, isMinimalImperfect_iff_forall_compl_singleton.2 ⟨hs.1, fun v ↦ ?_⟩⟩
  have he : (G.induce (s.erase v.val : Set V)).IsPerfect :=
    by_contra fun h ↦ hs.not_lt h (Finset.erase_ssubset v.property)
  refine ((Embedding.induce _).isoInduceImage _).isPerfect_iff.2 (he.induce_of_subset ?_)
  rw [Embedding.coe_induce]
  rintro _ ⟨w, hw, rfl⟩
  exact Finset.mem_erase.2 ⟨Subtype.coe_ne_coe.2 (Set.mem_compl_singleton_iff.1 hw), w.property⟩

namespace IsMinimalImperfect

variable (hG : G.IsMinimalImperfect)
include hG

/-- A minimal imperfect graph has a finite vertex type: an imperfect graph has an imperfect finite
induced subgraph, which must be the whole graph. -/
theorem finite : Finite V := by
  by_contra hV
  obtain ⟨s, hs⟩ := exists_finset_not_isPerfect_induce hG.not_isPerfect
  exact hs (hG.isPerfect_induce fun h ↦ hV (Set.finite_univ_iff.1 (h ▸ s.finite_toSet)))

/-- A graph without edges is perfect, so a minimal imperfect graph has an edge. -/
theorem ne_bot : G ≠ ⊥ := by
  rintro rfl
  exact hG.not_isPerfect isPerfect_bot

/-- A minimal imperfect graph has a vertex. -/
theorem nonempty : Nonempty V := by
  obtain ⟨u, -, -⟩ := ne_bot_iff_exists_adj.1 hG.ne_bot
  exact ⟨u⟩

/-- A minimal imperfect graph has an edge, so its clique number is at least two. -/
theorem two_le_cliqueNum : 2 ≤ G.cliqueNum := by
  have := hG.finite
  obtain ⟨u, v, huv⟩ := ne_bot_iff_exists_adj.1 hG.ne_bot
  exact huv.two_le_cliqueNum

/-- A minimal imperfect graph cannot be coloured with as many colours as its clique number. -/
theorem not_colorable_cliqueNum : ¬G.Colorable G.cliqueNum := by
  have := hG.finite
  refine fun hc ↦ hG.not_isPerfect (isPerfect_iff_of_finite.2 fun s ↦ ?_)
  by_cases hs : s = Set.univ
  · -- the whole graph has `χ = ω`, since `χ ≤ ω` by the colouring and `ω ≤ χ` always
    subst hs
    rw [chromaticNumber_congr G.induceUnivIso, cliqueNum_congr G.induceUnivIso]
    exact hc.chromaticNumber_le.antisymm cliqueNum_le_chromaticNumber
  · exact (hG.isPerfect_induce hs).chromaticNumber_eq_cliqueNum

/-- Deleting a nonempty set of vertices from a minimal imperfect graph leaves a graph that can be
coloured with as many colours as the clique number of the whole graph. -/
theorem colorable_induce_compl {S : Set V} (hS : S.Nonempty) :
    (G.induce Sᶜ).Colorable G.cliqueNum := by
  have := hG.finite
  exact (hG.isPerfect_induce (Set.compl_ne_univ.2 hS)).colorable_cliqueNum.mono
    (G.cliqueNum_induce_le _)

/-- The chromatic number of a minimal imperfect graph is one more than its clique number. -/
theorem chromaticNumber_eq_cliqueNum_add_one : G.chromaticNumber = G.cliqueNum + 1 := by
  obtain ⟨v⟩ := hG.nonempty
  rw [chromaticNumber_eq_iff_colorable_not_colorable]
  refine ⟨?_, hG.not_colorable_cliqueNum⟩
  -- the deleted vertex takes a new colour
  have hv : G.IsIndepSet {v} := Set.pairwise_singleton v _
  exact hv.colorable_succ (hG.colorable_induce_compl (Set.singleton_nonempty v))

/-- In a minimal imperfect graph, deleting a nonempty independent set `S` does not lower the
clique number. -/
theorem cliqueNum_induce_compl_eq {S : Set V} (hS : G.IsIndepSet S) (hne : S.Nonempty) :
    (G.induce Sᶜ).cliqueNum = G.cliqueNum := by
  have := hG.finite
  refine (G.cliqueNum_induce_le _).antisymm (Nat.le_of_not_lt fun hlt ↦ ?_)
  -- otherwise `G ∖ S` needs at most `ω(G) - 1` colours and `S` takes one more
  have hc := (hG.isPerfect_induce (Set.compl_ne_univ.2 hne)).colorable_cliqueNum
  exact hG.not_colorable_cliqueNum ((hS.colorable_succ hc).mono hlt)

/-- In a minimal imperfect graph, every nonempty independent set `S` is disjoint from some clique
with as many vertices as the clique number. -/
theorem exists_isNClique_cliqueNum_disjoint {S : Set V} (hS : G.IsIndepSet S)
    (hne : S.Nonempty) : ∃ K : Finset V, G.IsNClique G.cliqueNum K ∧ Disjoint (K : Set V) S := by
  obtain ⟨K, hK⟩ := (G.induce Sᶜ).exists_isNClique_cliqueNum
  rw [hG.cliqueNum_induce_compl_eq hS hne, isNClique_induce_iff] at hK
  exact ⟨_, hK, Set.subset_compl_iff_disjoint_right.1 (Finset.map_subtype_subset K)⟩

/-- Every vertex of a minimal imperfect graph has at least as many neighbours as the clique number
of the graph: otherwise some colour of an `ω(G)`-colouring of the other vertices would be free for
it. -/
theorem cliqueNum_le_degree (v : V) [Fintype (G.neighborSet v)] : G.cliqueNum ≤ G.degree v := by
  by_contra! hlt
  exact hG.not_colorable_cliqueNum ((hG.colorable_induce_compl
    (Set.singleton_nonempty v)).of_induce_compl_singleton_of_degree_lt hlt)

/-- A minimal imperfect graph has no dominated vertex: for distinct vertices `u` and `v`, some
neighbour of `u` is not a neighbour of `v`. Otherwise `u` could take the colour of `v` in an
`ω(G)`-colouring of the other vertices. Nonadjacency of `u` and `v` is not assumed, since it
follows from the inclusion of neighbourhoods. -/
theorem not_neighborSet_subset {u v : V} (huv : u ≠ v) : ¬G.neighborSet u ⊆ G.neighborSet v :=
  fun hsub ↦ hG.not_colorable_cliqueNum <| (hG.colorable_induce_compl
    (Set.singleton_nonempty u)).of_induce_compl_singleton_of_neighborSet_subset huv hsub

end IsMinimalImperfect

/-- The complement of a minimal imperfect graph is minimal imperfect, by Lovász's perfect graph
theorem. -/
theorem IsMinimalImperfect.compl (hG : G.IsMinimalImperfect) : Gᶜ.IsMinimalImperfect where
  not_isPerfect := by simpa using hG.not_isPerfect
  isPerfect_induce s hs := by simpa using hG.isPerfect_induce hs

/-- A graph is minimal imperfect exactly when its complement is. -/
@[simp]
theorem isMinimalImperfect_compl_iff : Gᶜ.IsMinimalImperfect ↔ G.IsMinimalImperfect :=
  ⟨fun h ↦ by simpa using h.compl, IsMinimalImperfect.compl⟩

private theorem IsMinimalImperfect.of_iso (hG : G.IsMinimalImperfect) (e : G ≃g H) :
    H.IsMinimalImperfect := by
  refine ⟨fun h ↦ hG.not_isPerfect (e.isPerfect_iff.2 h), fun t ht ↦ ?_⟩
  have hne : e ⁻¹' t ≠ Set.univ := by
    rwa [Ne, Set.preimage_eq_univ_iff, e.surjective.range_eq, Set.univ_subset_iff]
  exact (e.induce e.bijective.bijOn_preimage).isPerfect_iff.1 (hG.isPerfect_induce hne)

/-- Being minimal imperfect is invariant under graph isomorphisms. -/
theorem Iso.isMinimalImperfect_iff (e : G ≃g H) :
    G.IsMinimalImperfect ↔ H.IsMinimalImperfect :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- An imperfect induced subgraph of a minimal imperfect graph is isomorphic to the
whole graph. -/
theorem IsMinimalImperfect.nonempty_iso_of_isIndContained (hG : G.IsMinimalImperfect)
    (he : H ⊴ G) (hH : ¬H.IsPerfect) : Nonempty (G ≃g H) := by
  obtain ⟨s, ⟨e⟩⟩ := isIndContained_iff_exists_iso_induce.mp he
  have hs : s = Set.univ := by
    by_contra h
    exact hH (e.isPerfect_iff.mpr (hG.isPerfect_induce h))
  subst s
  exact ⟨G.induceUnivIso.symm.trans e.symm⟩

/-- In a minimal imperfect graph `G`, the clique number and the independence number add up to
less than the number of vertices: every vertex has at least `ω(G)` neighbours, and, since the
complement is minimal imperfect too, at least `α(G)` non-neighbours. -/
theorem IsMinimalImperfect.cliqueNum_add_indepNum_lt_natCard (hG : G.IsMinimalImperfect) :
    G.cliqueNum + G.indepNum < Nat.card V := by
  classical
  have := hG.finite
  have := Fintype.ofFinite V
  obtain ⟨v⟩ := hG.nonempty
  have h₁ := hG.cliqueNum_le_degree v
  have h₂ := hG.compl.cliqueNum_le_degree v
  rw [cliqueNum_compl, degree_compl] at h₂
  have := G.degree_lt_card_verts v
  rw [Nat.card_eq_fintype_card]
  omega

/-- A minimal imperfect graph has at least five vertices. -/
theorem IsMinimalImperfect.five_le_natCard (hG : G.IsMinimalImperfect) : 5 ≤ Nat.card V := by
  have h₁ := hG.two_le_cliqueNum
  have h₂ := hG.compl.two_le_cliqueNum
  have := hG.cliqueNum_add_indepNum_lt_natCard
  rw [cliqueNum_compl] at h₂
  omega

/-! ### Gasparian's bound -/

open Classical Finset in
/-- The independent sets of Gasparian's argument, indexed by `Option (A₀ × Fin ω(G))`: the set
`A₀` itself, and for `v ∈ A₀` and a colour `k` the colour class `k` of the colouring `c v` of
`G - v`. -/
private noncomputable def gasparianIndep [Fintype V] (A₀ : Finset V)
    (c : ∀ v : V, (G.induce {v}ᶜ).Coloring (Fin G.cliqueNum)) :
    Option (A₀ × Fin G.cliqueNum) → Finset V
  | none => A₀
  | some (v, k) => {x | ∃ hx : x ≠ v, ⟨x, hx⟩ ∈ (c v).colorClass k}

open Finset in
/-- In a minimal imperfect graph `G`, given an independent set `A₀` and colourings `c v` of `G - v`
with `ω(G)` colours, there are sets `K i` with `gasparianIndep A₀ c i` and `K i` disjoint for every
`i`, while `gasparianIndep A₀ c i` and `K j` meet in exactly one vertex whenever `i ≠ j`. -/
private theorem exists_card_gasparianIndep_inter_eq_one [Fintype V] [DecidableEq V]
    (hG : G.IsMinimalImperfect) {A₀ : Finset V} (hA₀ : G.IsIndepSet A₀)
    (c : ∀ v : V, (G.induce {v}ᶜ).Coloring (Fin G.cliqueNum)) :
    ∃ K : Option (A₀ × Fin G.cliqueNum) → Finset V, (∀ i, Disjoint (gasparianIndep A₀ c i) (K i)) ∧
      ∀ i j, i ≠ j → #(gasparianIndep A₀ c i ∩ K j) = 1 := by
  have hindep : ∀ i, G.IsIndepSet (gasparianIndep A₀ c i)
    | none => by simpa [gasparianIndep] using hA₀
    | some (v, k) => fun x hx y hy hxy hadj ↦ by
      simp only [gasparianIndep, coe_filter, mem_univ, true_and] at hx hy
      exact (c v).isIndepSet_colorClass k hx.2 hy.2 (Subtype.coe_ne_coe.1 hxy) (induce_adj.2 hadj)
  -- an `ω(G)`-clique disjoint from each independent set; any one will do for an empty set
  have hK (i) : ∃ K : Finset V, G.IsNClique G.cliqueNum K ∧ Disjoint (gasparianIndep A₀ c i) K := by
    rcases (gasparianIndep A₀ c i).eq_empty_or_nonempty with h | h
    · obtain ⟨K, hK⟩ := G.exists_isNClique_cliqueNum
      exact ⟨K, hK, by simp [h]⟩
    · obtain ⟨K, hK, hd⟩ := hG.exists_isNClique_cliqueNum_disjoint (hindep i) (coe_nonempty.2 h)
      exact ⟨K, hK, disjoint_coe.1 hd.symm⟩
  choose K hK hdisj using hK
  -- an `ω(G)`-clique missing two colour classes `k`, `k₀` of `c w` contains `w`, and `k = k₀`
  have key {w : A₀} {k k₀ S} (hS : G.IsNClique G.cliqueNum S)
      (hk : Disjoint (gasparianIndep A₀ c (some (w, k))) S)
      (hk₀ : Disjoint (gasparianIndep A₀ c (some (w, k₀))) S) : k = k₀ ∧ w.val ∈ S := by
    refine hS.eq_and_mem_of_coloring_induce_compl (c w) (fun x hx hxS hxk ↦ ?_)
      fun x hx hxS hxk ↦ ?_
    · exact Finset.disjoint_left.1 hk (by simpa [gasparianIndep] using ⟨hx, hxk⟩) hxS
    · exact Finset.disjoint_left.1 hk₀ (by simpa [gasparianIndep] using ⟨hx, hxk⟩) hxS
  have hK₀ : Disjoint A₀ (K none) := by simpa [gasparianIndep] using hdisj none
  -- each `v ∈ A₀` lies in every clique `K (some (v, k))`
  have hmem (v : A₀) (k) : v.val ∈ K (some (v, k)) := (key (hK _) (hdisj _) (hdisj _)).2
  refine ⟨K, hdisj, fun i j hij ↦ le_antisymm (card_le_one.2 fun x hx y hy ↦ by_contra fun hxy ↦
    hindep i (mem_inter.1 hx).1 (mem_inter.1 hy).1 hxy
      ((hK j).isClique (mem_inter.1 hx).2 (mem_inter.1 hy).2 hxy)) (card_pos.2 ?_)⟩
  rcases i with _ | ⟨w, k'⟩ <;> rcases j with _ | ⟨v, k⟩
  · exact (hij rfl).elim
  · exact ⟨v.val, mem_inter.2 ⟨by simp [gasparianIndep], hmem v k⟩⟩
  · -- `K none` avoids `A₀ ∋ w`, so it meets every colour class of `c w`
    refine not_disjoint_iff_nonempty_inter.1 fun h ↦ Finset.disjoint_left.1 hK₀ w.property ?_
    exact (key (k₀ := k') (hK none) h h).2
  · refine not_disjoint_iff_nonempty_inter.1 fun h ↦ ?_
    by_cases hwv : w = v
    · subst hwv
      exact hij (by rw [(key (hK _) h (hdisj _)).1])
    -- otherwise `K (some (v, k))` would contain the two non-adjacent vertices `w, v ∈ A₀`
    have hne : w.val ≠ v.val := Subtype.coe_ne_coe.2 hwv
    exact hA₀ w.property v.property hne ((hK _).isClique
      (key (k₀ := k') (hK _) h h).2 (hmem v k) hne)

/-- **Gasparian's bound**: a minimal imperfect graph satisfies `α(G) · ω(G) < Nat.card V`. -/
theorem IsMinimalImperfect.indepNum_mul_cliqueNum_lt_natCard (hG : G.IsMinimalImperfect) :
    G.indepNum * G.cliqueNum < Nat.card V := by
  classical
  have := hG.finite
  have := Fintype.ofFinite V
  have := hG.nonempty
  obtain ⟨A₀, hA₀⟩ := G.exists_isNIndepSet_indepNum
  obtain ⟨K, hdisj, hone⟩ := exists_card_gasparianIndep_inter_eq_one hG hA₀.isIndepSet
    fun v ↦ (hG.colorable_induce_compl (Set.singleton_nonempty v)).some
  have hcard : Fintype.card (Option (A₀ × Fin G.cliqueNum)) = G.indepNum * G.cliqueNum + 1 := by
    simp [hA₀.card_eq]
  -- the `α(G) · ω(G) + 1` pairs give at most `|V|` indices
  have := Fintype.card_le_card_of_card_inter_eq_one _ K hdisj hone
    (by simp [hcard, G.indepNum_pos.ne', G.cliqueNum_ne_zero_of_finite])
  rw [hcard, ← Nat.card_eq_fintype_card] at this
  omega

/-! ### Odd cycles -/

/-- An odd cycle on at least five vertices is minimal imperfect: it is not perfect, and deleting a
vertex leaves a path, which is bipartite. -/
theorem isMinimalImperfect_cycleGraph_of_odd {n : ℕ} (hn : 5 ≤ n) (ho : Odd n) :
    (cycleGraph n).IsMinimalImperfect := by
  refine isMinimalImperfect_iff_forall_compl_singleton.2
    ⟨not_isPerfect_cycleGraph_of_odd hn ho,
      fun v ↦ IsBipartite.isPerfect (colorable_induce_compl_singleton_cycleGraph v)⟩

/-- A triangle-free minimal imperfect graph is an odd cycle on at least five vertices. -/
theorem IsMinimalImperfect.exists_iso_cycleGraph_of_cliqueFree_three (hG : G.IsMinimalImperfect)
    (htri : G.CliqueFree 3) : ∃ n, 5 ≤ n ∧ Odd n ∧ Nonempty (G ≃g cycleGraph n) := by
  obtain ⟨n, hn, ho, he⟩ := htri.exists_odd_cycleGraph_isIndContained_of_not_isBipartite
    (fun hb ↦ hG.not_isPerfect hb.isPerfect)
  exact ⟨n, hn, ho, hG.nonempty_iso_of_isIndContained he (not_isPerfect_cycleGraph_of_odd hn ho)⟩

/-- A minimal imperfect graph with a vertex of degree two is an odd cycle on at least
five vertices. -/
theorem IsMinimalImperfect.exists_iso_cycleGraph_of_degree_eq_two (hG : G.IsMinimalImperfect)
    {v : V} [Fintype (G.neighborSet v)] (hv : G.degree v = 2) :
    ∃ n, 5 ≤ n ∧ Odd n ∧ Nonempty (G ≃g cycleGraph n) := by
  have := hG.finite
  apply hG.exists_iso_cycleGraph_of_cliqueFree_three
  intro s hs
  have hcard := hs.isClique.card_le_cliqueNum.trans (hG.cliqueNum_le_degree v)
  rw [hs.card_eq, hv] at hcard
  omega

/-! ### Graphs on at most five vertices -/

/-- Up to isomorphism the pentagon is the only imperfect graph on at most five vertices. -/
theorem isPerfect_iff_of_natCard_le_five [Finite V] (hV : Nat.card V ≤ 5) :
    G.IsPerfect ↔ ¬Nonempty (G ≃g cycleGraph 5) := by
  refine ⟨fun hG ⟨e⟩ ↦ not_isPerfect_cycleGraph_of_odd le_rfl (by decide)
    (e.isPerfect_iff.mp hG), fun h ↦ ?_⟩
  by_contra hG
  -- A minimal imperfect induced subgraph already uses all five vertices.
  obtain ⟨s, hs⟩ := exists_finset_isMinimalImperfect_induce hG
  have huniv : (s : Set V) = Set.univ := by
    by_contra hne
    have hcard := hs.five_le_natCard
    rw [Nat.card_coe_set_eq] at hcard
    exact (Set.ncard_lt_card hne).not_ge (hV.trans hcard)
  rw [huniv] at hs
  have hmin := G.induceUnivIso.isMinimalImperfect_iff.mp hs
  -- Both clique numbers are at least two and their sum is strictly below five.
  have htri : G.CliqueFree 3 := by
    intro t ht
    have hcl := ht.isClique.card_le_cliqueNum
    rw [ht.card_eq] at hcl
    have hi := hmin.compl.two_le_cliqueNum
    rw [cliqueNum_compl] at hi
    have := hmin.cliqueNum_add_indepNum_lt_natCard
    omega
  obtain ⟨n, hn, -, ⟨e⟩⟩ := hmin.exists_iso_cycleGraph_of_cliqueFree_three htri
  have he := Nat.card_congr e.toEquiv
  rw [Nat.card_fin] at he
  have hn5 : n = 5 := by omega
  subst hn5
  exact h ⟨e⟩

/-- On at most five vertices a graph admits a cover by as many cliques as its independence
number exactly when it is not isomorphic to the pentagon. -/
theorem colorable_compl_indepNum_iff_of_natCard_le_five [Finite V] (hV : Nat.card V ≤ 5) :
    Gᶜ.Colorable G.indepNum ↔ ¬Nonempty (G ≃g cycleGraph 5) := by
  refine ⟨fun hc ⟨e⟩ ↦ ?_, fun h ↦
    ((isPerfect_iff_of_natCard_le_five hV).mpr h).colorable_compl_indepNum⟩
  have hmin := e.isMinimalImperfect_iff.mpr
    (isMinimalImperfect_cycleGraph_of_odd le_rfl (by decide))
  exact hmin.compl.not_colorable_cliqueNum (by rwa [cliqueNum_compl])

/-! ### Minimum imperfect graphs -/

/-- A graph is *minimum imperfect* when it is a finite Berge graph that is not perfect, and every
Berge graph on fewer vertices is perfect. Graphs on fewer vertices are tested on the vertex types
`Fin n`; `SimpleGraph.IsMinimumImperfect.isPerfect_of_natCard_lt` gives the same conclusion on any
finite vertex type. -/
structure IsMinimumImperfect (G : SimpleGraph V) : Prop where
  /-- A minimum imperfect graph has a finite vertex type. -/
  finite : Finite V
  /-- A minimum imperfect graph is Berge. -/
  isBerge : G.IsBerge
  /-- A minimum imperfect graph is not perfect. -/
  not_isPerfect : ¬G.IsPerfect
  /-- Every Berge graph on `Fin n`, for `n` less than the number of vertices of a minimum
  imperfect graph, is perfect. -/
  isPerfect_of_lt ⦃n : ℕ⦄ : n < Nat.card V → ∀ H : SimpleGraph (Fin n), H.IsBerge → H.IsPerfect

namespace IsMinimumImperfect

variable (hG : G.IsMinimumImperfect)
include hG

/-- Every Berge graph with fewer vertices than a minimum imperfect graph is perfect. -/
theorem isPerfect_of_natCard_lt [Finite W] (hW : Nat.card W < Nat.card V) (hH : H.IsBerge) :
    H.IsPerfect := by
  let e := Iso.map (Finite.equivFin W) H
  exact e.isPerfect_iff.2 (hG.isPerfect_of_lt hW _ (e.isBerge_iff.1 hH))

/-- A minimum imperfect graph is minimal imperfect: its proper induced subgraphs are Berge graphs
with fewer vertices. -/
theorem isMinimalImperfect : G.IsMinimalImperfect := by
  have := hG.finite
  refine ⟨hG.not_isPerfect, fun s hs ↦ hG.isPerfect_of_natCard_lt ?_ (hG.isBerge.induce s)⟩
  rw [Nat.card_coe_set_eq]
  exact Set.ncard_lt_card hs

/-- The complement of a minimum imperfect graph is minimum imperfect. -/
theorem compl : Gᶜ.IsMinimumImperfect where
  finite := hG.finite
  isBerge := hG.isBerge.compl
  not_isPerfect := by simpa using hG.not_isPerfect
  isPerfect_of_lt _ hn H hH := by
    simpa using hG.isPerfect_of_lt hn Hᶜ hH.compl

end IsMinimumImperfect

/-- A graph is minimum imperfect exactly when its complement is. -/
@[simp]
theorem isMinimumImperfect_compl_iff : Gᶜ.IsMinimumImperfect ↔ G.IsMinimumImperfect :=
  ⟨fun h ↦ by simpa using h.compl, IsMinimumImperfect.compl⟩

private theorem IsMinimumImperfect.of_iso (hG : G.IsMinimumImperfect) (e : G ≃g H) :
    H.IsMinimumImperfect := by
  have := hG.finite
  have hcard := Nat.card_congr e.toEquiv
  exact ⟨.of_equiv _ e.toEquiv, e.isBerge_iff.1 hG.isBerge,
    fun h ↦ hG.not_isPerfect (e.isPerfect_iff.2 h), fun n hn ↦ hG.isPerfect_of_lt (hcard ▸ hn)⟩

/-- Being minimum imperfect is invariant under graph isomorphisms. -/
theorem Iso.isMinimumImperfect_iff (e : G ≃g H) :
    G.IsMinimumImperfect ↔ H.IsMinimumImperfect :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- If some Berge graph is not perfect, then some graph on some `Fin n` is minimum imperfect: take
`n` least such that some Berge graph on `Fin n` is not perfect. -/
theorem IsBerge.exists_isMinimumImperfect (hB : G.IsBerge) (hP : ¬G.IsPerfect) :
    ∃ (n : ℕ) (H : SimpleGraph (Fin n)), H.IsMinimumImperfect := by
  classical
  -- a finite induced subgraph that is not perfect, moved to `Fin n`
  have hex : ∃ n, ∃ H : SimpleGraph (Fin n), H.IsBerge ∧ ¬H.IsPerfect := by
    obtain ⟨s, hs⟩ := exists_finset_not_isPerfect_induce hP
    let e := Iso.map (Finite.equivFin (s : Set V)) (G.induce (s : Set V))
    exact ⟨_, _, e.isBerge_iff.1 (hB.induce _), fun h ↦ hs (e.isPerfect_iff.2 h)⟩
  obtain ⟨H, hHB, hHP⟩ := Nat.find_spec hex
  refine ⟨_, H, inferInstance, hHB, hHP, fun m hm H' hH' ↦ ?_⟩
  rw [Nat.card_fin] at hm
  by_contra hP'
  exact Nat.find_min hex hm ⟨H', hH', hP'⟩

end SimpleGraph
