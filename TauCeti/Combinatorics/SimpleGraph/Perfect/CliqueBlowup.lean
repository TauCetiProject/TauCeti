/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Perfect.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

import TauCeti.Combinatorics.SimpleGraph.Perfect.Complement
import TauCeti.Combinatorics.SimpleGraph.Perfect.Replicate
import TauCeti.Combinatorics.SimpleGraph.Maps

/-!
# Clique blow-ups and weighted covers

Replacing each vertex by a clique turns clique weight into cardinality and a colouring
into a cover by independent sets with prescribed multiplicities. This allows different
parts of a graph to be coloured separately with a specified number of colours per vertex.

* `SimpleGraph.IsPerfect.cliqueBlowup` specializes Lovász's replication lemma to natural weights.
* `SimpleGraph.isGreatest_cliqueNum_cliqueBlowup` identifies the clique number with the
  maximum weight of a finite clique when the weights of finite cliques are bounded.
* `SimpleGraph.IsPerfect.exists_weighted_cover` is Lovász's weighted cover theorem in the
  form used by Chvátal and Sbihi in *Bull-free Berge graphs are perfect*, The Homogeneous
  Pair Lemma. Compactness in `SimpleGraph.IsPerfect.colorable_compl_of_indepSetFree` allows
  the vertex type to be infinite.
-/

public section

namespace SimpleGraph

open scoped Finset

variable {V : Type*} {G : SimpleGraph V} {w : V → ℕ} {k : ℕ}

/-- Replace each vertex `v` by a clique of `w v` copies, deleting vertices of weight zero.
Copies of distinct vertices are adjacent exactly when their originals are adjacent. -/
def cliqueBlowup (G : SimpleGraph V) (w : V → ℕ) : SimpleGraph (Σ v, Fin (w v)) :=
  (Gᶜ.comap Sigma.fst)ᶜ

@[simp]
theorem cliqueBlowup_adj {a b : Σ v, Fin (w v)} :
    (G.cliqueBlowup w).Adj a b ↔ a ≠ b ∧ (a.1 = b.1 ∨ G.Adj a.1 b.1) :=
  compl_comap_compl_adj G

/-- Clique blow-ups preserve perfection, even for unbounded weights. -/
theorem IsPerfect.cliqueBlowup (hG : G.IsPerfect) (w : V → ℕ) :
    (G.cliqueBlowup w).IsPerfect :=
  hG.compl_comap_compl Sigma.fst

/-- A set of copies is a clique exactly when its projection is a clique. -/
theorem isClique_cliqueBlowup_iff {s : Set (Σ v, Fin (w v))} :
    (G.cliqueBlowup w).IsClique s ↔ G.IsClique (Sigma.fst '' s) := by
  constructor
  · intro hs
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    exact (cliqueBlowup_adj.mp (hs ha hb (ne_of_apply_ne Sigma.fst hab))).2.resolve_left hab
  · intro hs a ha b hb hab
    exact cliqueBlowup_adj.mpr ⟨hab, or_iff_not_imp_left.mpr
      (hs (Set.mem_image_of_mem _ ha) (Set.mem_image_of_mem _ hb))⟩

/-- All copies over a finite clique form a clique of size equal to its weight. -/
theorem IsClique.isNClique_cliqueBlowup {s : Finset V} (hs : G.IsClique s) (w : V → ℕ) :
    (G.cliqueBlowup w).IsNClique (∑ v ∈ s, w v) (s.sigma fun v ↦ Finset.univ) := by
  refine ⟨isClique_cliqueBlowup_iff.mpr (hs.subset ?_), by simp [Finset.card_sigma]⟩
  rintro _ ⟨a, ha, rfl⟩
  exact (Finset.mem_sigma.mp ha).1

/-- A clique of `n` copies projects to a finite clique of weight at least `n`. -/
theorem IsNClique.exists_isClique_le_weight {s : Finset (Σ v, Fin (w v))} {n : ℕ}
    (hs : (G.cliqueBlowup w).IsNClique n s) :
    ∃ t : Finset V, G.IsClique t ∧ n ≤ ∑ v ∈ t, w v := by
  classical
  have hp : G.IsClique (s.image Sigma.fst : Set V) := by
    rw [Finset.coe_image]
    exact isClique_cliqueBlowup_iff.mp hs.isClique
  refine ⟨_, hp, ?_⟩
  rw [← hs.card_eq, ← (hp.isNClique_cliqueBlowup w).card_eq]
  exact Finset.card_le_card fun a ha ↦
    Finset.mem_sigma.mpr ⟨Finset.mem_image_of_mem _ ha, Finset.mem_univ _⟩

/-- A uniform bound on clique weights is precisely a bound on finite clique sizes in the
blow-up. This formulation also works when there is no finite bound. -/
theorem cliqueFree_cliqueBlowup_iff :
    (G.cliqueBlowup w).CliqueFree (k + 1) ↔
      ∀ s : Finset V, G.IsClique s → ∑ v ∈ s, w v ≤ k := by
  constructor
  · intro h s hs
    exact le_of_not_gt fun hlt ↦ (hs.isNClique_cliqueBlowup w).not_cliqueFree (h.mono hlt)
  · intro h s hs
    obtain ⟨t, ht, hle⟩ := hs.exists_isClique_le_weight
    exact Nat.not_succ_le_self _ (hle.trans (h t ht))

/-- For bounded clique weights, the clique number of the blow-up is the greatest weight
of a finite clique. Without boundedness the natural-valued supremum can be zero. -/
theorem isGreatest_cliqueNum_cliqueBlowup
    (h : ∀ s : Finset V, G.IsClique s → ∑ v ∈ s, w v ≤ k) :
    IsGreatest {n | ∃ s : Finset V, G.IsClique s ∧ ∑ v ∈ s, w v = n}
      (G.cliqueBlowup w).cliqueNum := by
  have hf := cliqueFree_cliqueBlowup_iff.mpr h
  have hub : ∀ s : Finset V, G.IsClique s → ∑ v ∈ s, w v ≤ (G.cliqueBlowup w).cliqueNum := by
    intro s hs
    exact le_csSup ⟨k, fun n ⟨t, ht⟩ ↦ le_of_not_gt fun hn ↦ ht.not_cliqueFree (hf.mono hn)⟩
      ⟨_, hs.isNClique_cliqueBlowup w⟩
  obtain ⟨t, ht⟩ := (G.cliqueBlowup w).exists_isNClique_cliqueNum
  obtain ⟨s, hs, hle⟩ := ht.exists_isClique_le_weight
  refine ⟨⟨s, hs, le_antisymm (hub s hs) hle⟩, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact hub s hs

/-- Projecting the colour classes of a clique blow-up covers each original vertex exactly
as many times as it has copies. -/
theorem Colorable.exists_weighted_cover (hc : (G.cliqueBlowup w).Colorable k) :
    ∃ S : Fin k → Set V, (∀ i, G.IsIndepSet (S i)) ∧ ∀ v, {i | v ∈ S i}.ncard = w v := by
  obtain ⟨c⟩ := hc
  let f (v : V) (j : Fin (w v)) := c ⟨v, j⟩
  refine ⟨fun i ↦ {v | i ∈ Set.range (f v)}, ?_, fun v ↦ ?_⟩
  · rintro i u ⟨a, ha⟩ v ⟨b, hb⟩ huv hadj
    exact c.valid (cliqueBlowup_adj.mpr
      ⟨ne_of_apply_ne Sigma.fst huv, Or.inr hadj⟩) (ha.trans hb.symm)
  · have hinj : Function.Injective (f v) := by
      intro a b hab
      by_contra hne
      exact c.valid ((cliqueBlowup_adj (w := w) (a := ⟨v, a⟩) (b := ⟨v, b⟩)).mpr
        ⟨by simpa using hne, Or.inl rfl⟩) hab
    exact (Set.ncard_range_of_injective hinj).trans (Nat.card_fin _)

/-- Lovász's weighted cover theorem. If every finite clique of a perfect graph has weight
at most `k`, there are `k` independent sets covering each vertex exactly its weight many times.
The sets may repeat and may be empty. -/
theorem IsPerfect.exists_weighted_cover (hG : G.IsPerfect)
    (h : ∀ s : Finset V, G.IsClique s → ∑ v ∈ s, w v ≤ k) :
    ∃ S : Fin k → Set V, (∀ i, G.IsIndepSet (S i)) ∧ ∀ v, {i | v ∈ S i}.ncard = w v := by
  have hf := (indepSetFree_compl _).mpr (cliqueFree_cliqueBlowup_iff.mpr h)
  have hc := (hG.cliqueBlowup w).compl.colorable_compl_of_indepSetFree hf
  rw [compl_compl] at hc
  exact hc.exists_weighted_cover

end SimpleGraph
