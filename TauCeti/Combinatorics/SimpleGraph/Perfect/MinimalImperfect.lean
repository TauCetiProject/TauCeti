/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Perfect.Berge

import TauCeti.Combinatorics.SimpleGraph.Clique.Basic
import TauCeti.Combinatorics.SimpleGraph.Coloring.Constructions
import TauCeti.Combinatorics.SimpleGraph.CycleGraph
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
* `SimpleGraph.isMinimalImperfect_compl_iff`, `SimpleGraph.isMinimumImperfect_compl_iff`: both
  notions are invariant under complementation.
* `SimpleGraph.IsMinimumImperfect.isMinimalImperfect`: a minimum imperfect graph is minimal
  imperfect.
* `SimpleGraph.IsBerge.exists_isMinimumImperfect`: if a Berge graph is not perfect, then some graph
  on some `Fin n` is minimum imperfect.
* `SimpleGraph.isMinimalImperfect_cycleGraph_of_odd`: odd cycles on at least five vertices are
  minimal imperfect.

## References

* M. Chudnovsky, N. Robertson, P. Seymour and R. Thomas, *The strong perfect graph theorem*,
  Annals of Mathematics 164 (2006), 51–229, p. 52, for minimum imperfect graphs.
* N. Trotignon, *Perfect graphs: a survey*, arXiv:1301.5149, 2013, for minimal imperfect
  graphs.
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
  refine ⟨fun h ↦ ⟨h.not_isPerfect, fun v ↦ h.isPerfect_induce ?_⟩, fun ⟨hG, h⟩ ↦ ⟨hG, ?_⟩⟩
  · simp [← Set.compl_empty, compl_inj_iff]
  · intro s hs
    obtain ⟨v, hv⟩ := (Set.ne_univ_iff_exists_notMem s).1 hs
    exact (h v).of_isIndContained
      (G.induceHomOfLE (Set.subset_compl_singleton_iff.2 hv)).isIndContained

namespace IsMinimalImperfect

variable (hG : G.IsMinimalImperfect)
include hG

/-- A minimal imperfect graph has a finite vertex type: an imperfect graph has an imperfect finite
induced subgraph, which must be the whole graph. -/
theorem finite : Finite V := by
  by_contra hV
  obtain ⟨s, hs⟩ : ∃ s : Finset V,
      (G.induce (s : Set V)).chromaticNumber ≠ (G.induce (s : Set V)).cliqueNum := by
    simpa [isPerfect_def] using hG.not_isPerfect
  have hne : (s : Set V) ≠ Set.univ := fun h ↦ hV (Set.finite_univ_iff.1 (h ▸ s.finite_toSet))
  exact hs (hG.isPerfect_induce hne).chromaticNumber_eq_cliqueNum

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
  have hne : Sᶜ ≠ Set.univ := by simpa [← Set.compl_empty, compl_inj_iff] using hS.ne_empty
  exact (hG.isPerfect_induce hne).colorable_cliqueNum.mono (G.cliqueNum_induce_le _)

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
  have hc := (hG.isPerfect_induce (s := Sᶜ) ?_).colorable_cliqueNum
  · exact hG.not_colorable_cliqueNum ((hS.colorable_succ hc).mono hlt)
  · simpa [← Set.compl_empty, compl_inj_iff] using hne.ne_empty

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
  classical
  by_contra! hlt
  obtain ⟨c⟩ := hG.colorable_induce_compl (Set.singleton_nonempty v)
  have hω : 0 < G.cliqueNum := by omega
  -- the colours of the neighbours of `v`, and a colour that none of them has
  let g : V → Fin G.cliqueNum := fun a ↦ if h : a = v then ⟨0, hω⟩ else c ⟨a, h⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := (G.neighborFinset v).image g) (t := Finset.univ)
    ((Finset.card_image_le).trans_lt (by simpa using hlt))
  refine hG.not_colorable_cliqueNum ⟨Coloring.mk (fun a ↦ if a = v then i else g a) ?_⟩
  intro a b hab
  by_cases ha : a = v <;> by_cases hb : b = v
  · exact absurd (ha.trans hb.symm) hab.ne
  · subst ha
    simp only [hb, ↓reduceIte]
    exact fun h ↦ hi (Finset.mem_image.2 ⟨b, (mem_neighborFinset _ _ _).2 hab, h.symm⟩)
  · subst hb
    simp only [ha, ↓reduceIte]
    exact fun h ↦ hi (Finset.mem_image.2 ⟨a, (mem_neighborFinset _ _ _).2 hab.symm, h⟩)
  · simp only [ha, hb, g, ↓reduceIte, ↓reduceDIte]
    exact c.valid (by simpa using hab)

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

/-- An odd cycle on at least five vertices is minimal imperfect: it is not perfect, and deleting a
vertex leaves a path, which is bipartite. -/
theorem isMinimalImperfect_cycleGraph_of_odd {n : ℕ} (hn : 5 ≤ n) (ho : Odd n) :
    (cycleGraph n).IsMinimalImperfect := by
  refine isMinimalImperfect_iff_forall_compl_singleton.2
    ⟨not_isPerfect_cycleGraph_of_odd hn ho, fun v ↦ IsBipartite.isPerfect ?_⟩
  -- a vertex below `v` gets the parity of its value, a vertex above `v` the other parity; as `n`
  -- is odd, the colours alternate along the path `v + 1, …, n - 1, 0, …, v - 1`
  let f : ({v}ᶜ : Set (Fin n)) → Bool := fun a ↦
    decide ((if (a : Fin n).val < v.val then (a : Fin n).val else (a : Fin n).val + 1) % 2 = 0)
  refine (Coloring.mk f fun {a b} hab ↦ ?_).colorable.mono (by simp)
  have ha : (a : Fin n) ≠ v := a.property
  have hb : (b : Fin n) ≠ v := b.property
  rw [induce_adj, TauCeti.cycleGraph_adj_iff_val (by omega)] at hab
  rw [Fin.ne_iff_vne] at ha hb
  obtain ⟨k, hk⟩ := ho
  have := (a : Fin n).isLt
  have := (b : Fin n).isLt
  have := v.isLt
  simp only [f, ne_eq, decide_eq_decide]
  split_ifs <;> omega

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
    obtain ⟨s, hs⟩ : ∃ s : Finset V,
        (G.induce (s : Set V)).chromaticNumber ≠ (G.induce (s : Set V)).cliqueNum := by
      simpa [isPerfect_def] using hP
    let e := Iso.map (Finite.equivFin (s : Set V)) (G.induce (s : Set V))
    refine ⟨_, _, e.isBerge_iff.1 (hB.induce _), fun h ↦ hs ?_⟩
    exact (e.isPerfect_iff.2 h).chromaticNumber_eq_cliqueNum
  obtain ⟨H, hHB, hHP⟩ := Nat.find_spec hex
  refine ⟨_, H, inferInstance, hHB, hHP, fun m hm H' hH' ↦ ?_⟩
  rw [Nat.card_fin] at hm
  by_contra hP'
  exact Nat.find_min hex hm ⟨H', hH', hP'⟩

end SimpleGraph
