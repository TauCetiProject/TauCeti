/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Perfect.Replicate

/-!
# Examples of vertex replication

Lovász's replication lemma preserves perfection. Equality of the chromatic and clique
numbers on the whole graph behaves differently.

* Replicating the sole vertex of a singleton graph gives an edge.
* Replicating a vertex of the pentagon makes both numbers three, but the original
  pentagon is still an induced subgraph.
* Adding a sixth vertex to a pentagon can make both numbers three in such a way that
  replication raises only the chromatic number. This counterexample is from R. Diestel,
  *Graph Theory*, sixth edition, Chapter 5, Exercise 47, p. 151.
-/

public section

open SimpleGraph

namespace TauCeti.ReplicationExample

/-- Replication on a singleton produces the complete graph on two vertices. -/
example {V : Type*} [Subsingleton V] (G : SimpleGraph V) (x : V) : G.replicate x = ⊤ := by
  ext u v
  have he (v : V) : v = x := Subsingleton.elim _ _
  cases u <;> cases v <;> simp [top_adj, he]

/-- Equality after replication need not imply perfection. -/
example :
    let H := (cycleGraph 5).replicate 0
    H.chromaticNumber = 3 ∧ H.cliqueNum = 3 ∧ ¬H.IsPerfect := by
  intro H
  have hc : H.Colorable 3 := by
    -- The neighbours of 0 share colour 1, leaving colour 2 for the replica.
    refine ⟨Coloring.mk (fun v ↦ v.elim 2 fun i ↦
      if i = 0 ∨ i = 2 then 0 else if i = 3 then 2 else 1) ?_⟩
    simp only [H, Option.forall, replicate_adj_some_some, replicate_adj_none_some,
      replicate_adj_some_none, cycleGraph_adj, SimpleGraph.irrefl, false_implies, true_and]
    decide
  have ht : H.IsClique (↑({none, some 0, some 1} : Finset (Option (Fin 5)))) := by
    simp [H, isClique_insert, cycleGraph_adj]
  have hω : H.cliqueNum = 3 := by
    have hu := (cliqueNum_le_chromaticNumber (G := H)).trans hc.chromaticNumber_le
    exact le_antisymm (by exact_mod_cast hu) (by simpa using ht.card_le_cliqueNum)
  refine ⟨hc.chromaticNumber_le.antisymm ?_, hω, fun hp ↦ ?_⟩
  · simpa [hω] using (cliqueNum_le_chromaticNumber (G := H))
  · exact not_isPerfect_cycleGraph_of_odd (by decide : 5 ≤ 5) (by decide)
      (hp.of_isIndContained (Embedding.replicateSome (cycleGraph 5) 0).isIndContained)

/-! ## Diestel's counterexample -/

/-- The cycle 0, 5, 1, 2, 3 with vertex 4 joined to 0, 2 and 3. -/
private abbrev graph : SimpleGraph (Fin 6) :=
  fromRel fun u v ↦ (u = 0 ∧ v = 5) ∨ (u = 5 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 0) ∨ (u = 4 ∧ (v = 0 ∨ v = 2 ∨ v = 3))

private theorem threeColorable : graph.Colorable 3 := by
  refine ⟨Coloring.mk (fun i ↦ if i = 0 ∨ i = 2 then 0 else if i = 3 ∨ i = 5 then 1 else 2) ?_⟩
  simp only [graph, fromRel_adj]
  decide

private theorem triangle : graph.IsClique (↑({2, 3, 4} : Finset (Fin 6))) := by
  simp [isClique_insert, graph, fromRel_adj]

private theorem not_threeColorable_replicate : ¬(graph.replicate 1).Colorable 3 := by
  rintro ⟨c⟩
  -- In each diamond, the two nonadjacent vertices must take the same third colour.
  have forced : ∀ a b x y : Fin 3, a ≠ b → a ≠ x → b ≠ x → a ≠ y → b ≠ y → x = y := by
    decide
  have h (i j : Fin 6) (hij : graph.Adj i j) : c (some i) ≠ c (some j) :=
    c.valid (replicate_adj_some_some.mpr hij)
  have hn (i : Fin 6) (hi : i = 1 ∨ graph.Adj 1 i) : c none ≠ c (some i) :=
    c.valid (replicate_adj_none_some.mpr hi)
  have h02 := forced _ _ _ _ (h 3 4 (by decide)) (h 3 0 (by decide)) (h 4 0 (by decide))
    (h 3 2 (by decide)) (h 4 2 (by decide))
  have h25 := forced _ _ _ _ (hn 1 (by decide)) (hn 2 (by decide)) (h 1 2 (by decide))
    (hn 5 (by decide)) (h 1 5 (by decide))
  exact h 0 5 (by decide) (h02.trans h25)

private theorem cliqueNum_replicate : (graph.replicate 1).cliqueNum = 3 := by
  have ht : (graph.replicate 1).IsClique (↑({some 2, some 3, some 4} :
      Finset (Option (Fin 6)))) := by
    simp [isClique_insert]
  refine le_antisymm ?_ (by simpa using ht.card_le_cliqueNum)
  obtain ⟨s, hs, hcard⟩ := (graph.replicate 1).exists_isNClique_cliqueNum
  rw [← hcard]
  by_cases hn : none ∈ s
  · -- A clique through the replica cannot contain both 2 and 5.
    have hmem (i : Fin 6) (hi : some i ∈ s) : i = 1 ∨ i = 2 ∨ i = 5 := by
      have ha := replicate_adj_none_some.mp (hs hn hi (by simp))
      simp [graph, fromRel_adj] at ha
      tauto
    let j : Fin 6 := if some 2 ∈ s then 2 else 5
    suffices s ⊆ {none, some 1, some j} from
      (Finset.card_le_card this).trans Finset.card_le_three
    rintro (_ | i) hi
    · simp
    rcases hmem i hi with rfl | rfl | rfl
    · simp
    · simp [j, hi]
    · have h2 : some 2 ∉ s := fun h2 ↦
        absurd (replicate_adj_some_some.mp (hs h2 hi (by decide))) (by decide)
      simp [j, h2]
  · -- A clique missing the replica embeds into the original three-colourable graph.
    have h := threeColorable.card_le_of_pairwise_adj (fun v : s ↦ v.val.getD 0) (by
      rintro ⟨_ | i, hi⟩ ⟨_ | j, hj⟩ hne
      · exact (hn hi).elim
      · exact (hn hi).elim
      · exact (hn hj).elim
      exact replicate_adj_some_some.mp (hs hi hj (fun e ↦ hne (Subtype.ext e))))
    simpa using h

/-- Replicating vertex 1 breaks equality even though the original graph has χ = ω. -/
theorem exists_replication_counterexample :
    ∃ G : SimpleGraph (Fin 6), G.chromaticNumber = 3 ∧ G.cliqueNum = 3 ∧
      (G.replicate 1).chromaticNumber = 4 ∧ (G.replicate 1).cliqueNum = 3 := by
  refine ⟨graph, ?_⟩
  have hω : graph.cliqueNum = 3 := by
    obtain ⟨s, hs⟩ := graph.exists_isNClique_cliqueNum
    refine le_antisymm ?_ (by simpa using triangle.card_le_cliqueNum)
    rw [← hs.card_eq]
    exact hs.isClique.card_le_of_colorable threeColorable
  refine ⟨threeColorable.chromaticNumber_le.antisymm ?_, hω, ?_, cliqueNum_replicate⟩
  · simpa using triangle.card_le_chromaticNumber
  · have hc : (graph.replicate 1).Colorable 4 := by
      obtain ⟨c⟩ := threeColorable
      refine ⟨Coloring.mk (fun v ↦ v.elim (Fin.last 3) fun i ↦ (c i).castSucc) ?_⟩
      rintro (_ | i) (_ | j) hij
      · exact (hij.ne rfl).elim
      · exact (Fin.castSucc_ne_last _).symm
      · exact Fin.castSucc_ne_last _
      · exact Fin.castSucc_injective _ |>.ne (c.valid (replicate_adj_some_some.mp hij))
    have hχ : (graph.replicate 1).chromaticNumber = (↑(3 : ℕ) + 1) :=
      (chromaticNumber_eq_iff_colorable_not_colorable (n := 3)).mpr
        ⟨hc, not_threeColorable_replicate⟩
    rw [hχ, ← Nat.cast_add_one]
    exact Nat.cast_ofNat

end TauCeti.ReplicationExample
