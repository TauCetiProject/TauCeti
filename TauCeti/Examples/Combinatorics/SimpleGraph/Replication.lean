/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Perfect.Replicate
import Mathlib.Combinatorics.SimpleGraph.FiveWheelLike
import TauCeti.Combinatorics.SimpleGraph.Clique.Basic
import TauCeti.Combinatorics.SimpleGraph.Coloring.Constructions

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
  have hw : (graph.replicate 1).IsFiveWheelLike 2 0 (some 2) (some 0) (some 5)
      {some 3, some 4} {none, some 1} := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [isNClique_iff, isClique_insert, graph, fromRel_adj]
  exact hw.not_colorable_succ

private theorem threeColorable_old :
    ((graph.replicate 1).induce ({none} : Set (Option (Fin 6)))ᶜ).Colorable 3 := by
  rw [← Set.compl_range_some, compl_compl]
  have he : ⇑(Embedding.replicateSome graph 1) = some := funext Embedding.replicateSome_apply
  rw [← he]
  exact (colorable_congr (Embedding.replicateSome graph 1).isoInduceRange).mp threeColorable

private theorem cliqueNum_replicate : (graph.replicate 1).cliqueNum = 3 := by
  have ht := (Embedding.replicateSome graph 1).toHom.isNClique_image
    (show graph.IsNClique 3 {2, 3, 4} from ⟨triangle, by decide⟩)
  refine le_antisymm ?_ (ht.card_eq ▸ ht.isClique.card_le_cliqueNum)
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
  · have h := threeColorable_old.card_le_of_pairwise_adj
      (fun v : s ↦ ⟨v.val, fun e ↦ hn (e ▸ v.property)⟩) (by
        intro u v huv
        exact hs u.property v.property (fun e ↦ huv (Subtype.ext e)))
    simpa using h

/-- Replicating vertex 1 breaks equality even though the original graph has χ = ω. -/
theorem exists_replication_counterexample :
    ∃ G : SimpleGraph (Fin 6), G.chromaticNumber = 3 ∧ G.cliqueNum = 3 ∧
      (G.replicate 1).chromaticNumber = 4 ∧ (G.replicate 1).cliqueNum = 3 := by
  refine ⟨graph, ?_⟩
  have hω : graph.cliqueNum = 3 := by
    exact le_antisymm
      (Nat.lt_succ_iff.mp (threeColorable.cliqueFree (by decide : 3 < 4)).cliqueNum_lt)
      (by simpa using triangle.card_le_cliqueNum)
  refine ⟨threeColorable.chromaticNumber_le.antisymm ?_, hω, ?_, cliqueNum_replicate⟩
  · simpa using triangle.card_le_chromaticNumber
  · have hs : (graph.replicate 1).IsIndepSet {none} := Set.pairwise_singleton _ _
    have hc := hs.colorable_succ threeColorable_old
    have hχ : (graph.replicate 1).chromaticNumber = (↑(3 : ℕ) + 1) :=
      (chromaticNumber_eq_iff_colorable_not_colorable (n := 3)).mpr
        ⟨hc, not_threeColorable_replicate⟩
    rw [hχ, ← Nat.cast_add_one]
    exact Nat.cast_ofNat

end TauCeti.ReplicationExample
