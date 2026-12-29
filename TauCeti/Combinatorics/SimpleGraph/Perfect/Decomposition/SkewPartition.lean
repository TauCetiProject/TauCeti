/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Perfect.StarCutset

import TauCeti.Combinatorics.SimpleGraph.Clique.Basic
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected
import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import TauCeti.Combinatorics.SimpleGraph.PathGraph.Basic
import TauCeti.Combinatorics.SimpleGraph.Perfect.CliqueBlowup

/-!
# Balanced skew partitions

A skew partition separates a graph on one side and its complement on the other. Balance
controls the parity of induced paths across the separation. It allows us to add a vertex
adjacent to precisely one of two sets partitioning the separator and complete to each
other, without introducing an odd hole or antihole.

In a minimum imperfect graph this construction on smaller vertex sets gives colourings
that split the separator in the same way. Any clique lies on one side of the separation,
so the two resulting bounds on clique numbers hold globally. Together with perfection
of proper induced subgraphs they contradict Gasparian's strict bound on the product of
the independence and clique numbers.

## References

* M. Chudnovsky, N. Robertson, P. Seymour and R. Thomas, *The strong perfect graph theorem*,
  Annals of Mathematics 164 (2006), pp. 54–56, Theorem 1.5.
* G. S. Gasparian, *Minimal imperfect graphs: a simple approach*, Combinatorica 16 (1996),
  209–212, for the bound used in the last step.
-/

public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {A B X Y S : Set V}

/-- A skew partition splits the vertices into a disconnected set and a set disconnected
in the complement. -/
structure IsSkewPartition (G : SimpleGraph V) (A B : Set V) : Prop where
  /-- The two sets partition the vertex set. -/
  isCompl : IsCompl A B
  /-- The first side is disconnected. -/
  not_preconnected_left : ¬(G.induce A).Preconnected
  /-- The second side is disconnected in the complement. -/
  not_preconnected_compl_right : ¬(Gᶜ.induce B).Preconnected

/-- A pair is balanced if induced paths of length at least two with ends in the second
set and interior in the first have even length, and likewise after exchanging the sets
and complementing the graph. On an induced path the length bound excludes precisely
single edges and trivial paths. -/
structure IsBalanced (G : SimpleGraph V) (A B : Set V) : Prop where
  /-- Parity of paths through the first set. -/
  even_length ⦃u v : V⦄ ⦃p : G.Walk u v⦄ : u ∈ B → v ∈ B → p.IsInducedPath →
    p.interior ⊆ A → 2 ≤ p.length → Even p.length
  /-- Parity of antipaths through the second set. -/
  even_length_compl ⦃u v : V⦄ ⦃p : Gᶜ.Walk u v⦄ : u ∈ A → v ∈ A → p.IsInducedPath →
    p.interior ⊆ B → 2 ≤ p.length → Even p.length

/-- Balance in terms of forbidden odd paths between nonadjacent vertices and forbidden
odd antipaths between adjacent vertices. -/
theorem isBalanced_iff :
    G.IsBalanced A B ↔
      (∀ u ∈ B, ∀ v ∈ B, ¬G.Adj u v → ∀ p : G.Walk u v, p.IsInducedPath →
        p.interior ⊆ A → ¬Odd p.length) ∧
      (∀ u ∈ A, ∀ v ∈ A, G.Adj u v → ∀ p : Gᶜ.Walk u v, p.IsInducedPath →
        p.interior ⊆ B → ¬Odd p.length) := by
  constructor
  · intro h
    have len {H : SimpleGraph V} {u v : V} {p : H.Walk u v} (hp : p.IsInducedPath)
        (ho : Odd p.length) (hn : ¬H.Adj u v) : 2 ≤ p.length := by
      have := ho.pos
      rw [hp.adj_iff_length_eq_one] at hn
      omega
    constructor
    · intro u hu v hv hn p hp hi ho
      exact Nat.not_even_iff_odd.mpr ho (h.even_length hu hv hp hi (len hp ho hn))
    · intro u hu v hv ha p hp hi ho
      exact Nat.not_even_iff_odd.mpr ho (h.even_length_compl hu hv hp hi
        (len hp ho fun hadj ↦ hadj.2 ha))
  · rintro ⟨hpath, hanti⟩
    constructor
    · intro u v p hu hv hp hi hl
      exact Nat.not_odd_iff_even.mp (hpath u hu v hv
        (hp.adj_iff_length_eq_one.not.mpr (by omega)) p hp hi)
    · intro u v p hu hv hp hi hl
      have hne := hp.isPath.nil_iff_eq.not.mp (Walk.not_nil_iff_lt_length.mpr (by omega))
      have ha : G.Adj u v := by
        by_contra hn
        have := hp.adj_iff_length_eq_one.mp ⟨hne, hn⟩
        omega
      exact Nat.not_odd_iff_even.mp (hanti u hu v hv ha p hp hi)

/-- A balanced skew partition is a skew partition whose two parts form a balanced pair. -/
structure IsBalancedSkewPartition (G : SimpleGraph V) (A B : Set V) : Prop
    extends G.IsSkewPartition A B, G.IsBalanced A B

/-- The two conditions for a balanced skew partition. -/
theorem isBalancedSkewPartition_iff :
    G.IsBalancedSkewPartition A B ↔ G.IsSkewPartition A B ∧ G.IsBalanced A B :=
  ⟨fun h ↦ ⟨h.toIsSkewPartition, h.toIsBalanced⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- Complementation exchanges the parts of a skew partition. -/
theorem IsSkewPartition.compl (h : G.IsSkewPartition A B) : Gᶜ.IsSkewPartition B A :=
  ⟨h.isCompl.symm, h.not_preconnected_compl_right, by simpa using h.not_preconnected_left⟩

@[simp] theorem isSkewPartition_compl :
    Gᶜ.IsSkewPartition B A ↔ G.IsSkewPartition A B :=
  ⟨fun h ↦ by simpa using h.compl, IsSkewPartition.compl⟩

/-- Complementation exchanges the parts of a balanced pair. -/
theorem IsBalanced.compl (h : G.IsBalanced A B) : Gᶜ.IsBalanced B A := by
  refine ⟨h.even_length_compl, ?_⟩
  rw [compl_compl]
  exact h.even_length

@[simp] theorem isBalanced_compl : Gᶜ.IsBalanced B A ↔ G.IsBalanced A B :=
  ⟨fun h ↦ by simpa using h.compl, IsBalanced.compl⟩

/-- Complementation exchanges the parts of a balanced skew partition. -/
theorem IsBalancedSkewPartition.compl (h : G.IsBalancedSkewPartition A B) :
    Gᶜ.IsBalancedSkewPartition B A :=
  ⟨h.toIsSkewPartition.compl, h.toIsBalanced.compl⟩

@[simp] theorem isBalancedSkewPartition_compl :
    Gᶜ.IsBalancedSkewPartition B A ↔ G.IsBalancedSkewPartition A B :=
  ⟨fun h ↦ by simpa using h.compl, IsBalancedSkewPartition.compl⟩

/-- Balance is preserved by shrinking either part. -/
theorem IsBalanced.mono (h : G.IsBalanced A B) (hX : X ⊆ A) (hY : Y ⊆ B) :
    G.IsBalanced X Y where
  even_length _ _ _ hu hv hp hi := h.even_length (hY hu) (hY hv) hp (hi.trans hX)
  even_length_compl _ _ _ hu hv hp hi :=
    h.even_length_compl (hX hu) (hX hv) hp (hi.trans hY)

/-- A vertex of the separator adjacent to all its other vertices makes it a star cutset. -/
theorem IsSkewPartition.isStarCutset (h : G.IsSkewPartition A B) {v : V} (hv : v ∈ B)
    (hadj : ∀ w ∈ B, w ≠ v → G.Adj v w) : G.IsStarCutset B :=
  isStarCutset_def.mpr ⟨⟨v, hv, hadj⟩, h.isCompl.symm.compl_eq.symm ▸ h.not_preconnected_left⟩

/-! ### Moving vertices across a balanced pair -/

/-- If the second part of a balanced pair splits into two sets complete to each other,
one can move either of them to the first part. -/
theorem IsBalanced.union_left (h : G.IsBalanced A (X ∪ Y)) (hc : G.IsCompleteBetween X Y) :
    G.IsBalanced (A ∪ Y) X := by
  classical
  constructor
  · intro u v p hu hv hp hi hl
    by_cases hy : Disjoint p.interior Y
    · exact h.even_length (.inl hu) (.inl hv) hp
        (fun _ hx ↦ (hi hx).resolve_right (Set.disjoint_left.mp hy hx)) hl
    obtain ⟨y, hyi, hyY⟩ := Set.not_disjoint_iff.mp hy
    -- A common neighbour on an induced path must be one step from each end.
    have hs := (Walk.mem_interior.mp hyi).1
    rw [← p.take_spec hs, Walk.length_append,
      (hp.takeUntil hs).adj_iff_length_eq_one.mp (hc hu hyY),
      (hp.dropUntil hs).adj_iff_length_eq_one.mp (hc hv hyY).symm]
    exact even_two
  · have start {u v : V} {p : Gᶜ.Walk u v} (hu : u ∈ A ∪ Y) (hp : p.IsInducedPath)
        (hi : p.interior ⊆ X) (hl : 2 ≤ p.length) : u ∈ A := by
      have huw := Walk.adj_snd (p := p) (Walk.not_nil_iff_lt_length.mpr (by omega))
      have hw : p.snd ∈ p.interior := by
        refine Walk.mem_interior.mpr ⟨List.mem_of_mem_tail (Walk.snd_mem_tail_support
          (Walk.not_nil_iff_lt_length.mpr (by omega))), huw.ne.symm, fun he ↦ ?_⟩
        have := hp.adj_iff_length_eq_one.mp (he ▸ huw)
        omega
      exact hu.resolve_right fun hy ↦ huw.2 (hc (hi hw) hy).symm
    intro u v p hu hv hp hi hl
    refine h.even_length_compl (start hu hp hi hl) (start hv hp.reverse ?_ ?_) hp
      (hi.trans Set.subset_union_left) hl
    · simpa using hi
    · simpa using hl

/-! ### Adding a vertex to a Berge graph -/

private theorem IsBalanced.even_of_pathGraph {n : ℕ} (h : G.IsBalanced A B)
    (f : pathGraph (n + 1) ↪g G) (hn : 2 ≤ n) (hu : f 0 ∈ B) (hv : f (Fin.last n) ∈ B)
    (hi : ∀ i, i ≠ 0 → i ≠ Fin.last n → f i ∈ A) : Even n := by
  obtain ⟨p, hp⟩ := (preconnected_pathGraph (n + 1) 0 (Fin.last n)).exists_walk_length_eq_dist
  have hl : (p.map f.toHom).length = n := by
    rw [Walk.length_map, hp, dist_pathGraph, Nat.dist_eq_sub_of_le (by simp)]
    simp
  have hind : p.IsInducedPath := ⟨p.isPath_of_length_eq_dist hp, p.isChordless_of_length_eq_dist hp⟩
  rw [← hl]
  refine h.even_length hu hv (hind.map f) ?_ (hl.symm ▸ hn)
  rw [Walk.interior_map f.injective]
  rintro _ ⟨i, hi', rfl⟩
  exact hi i (Walk.mem_interior.mp hi').2.1 (Walk.mem_interior.mp hi').2.2

private theorem IsBalanced.not_isIndContained_cycleGraph
    (h : G.IsBalanced (S \ X) (S ∩ X)) (hG : (G.induce S).IsBerge) {H : SimpleGraph (Option S)}
    (hold : ∀ u v : S, H.Adj (some u) (some v) ↔ G.Adj u v)
    (hnew : ∀ v : S, H.Adj none (some v) ↔ (v : V) ∈ X)
    {n : ℕ} (hn : 5 ≤ n) (ho : Odd n) : ¬cycleGraph n ⊴ H := by
  rintro ⟨e⟩
  by_cases he : none ∈ Set.range e
  case neg =>
    choose f hf using fun i ↦ Option.ne_none_iff_exists.mp (fun hi ↦ he ⟨i, hi⟩)
    refine (isBerge_def.mp hG n hn ho).1 ⟨⟨⟨f, ?_⟩, ?_⟩⟩
    · intro i j hij
      exact e.injective ((hf i).symm.trans ((congrArg some hij).trans (hf j)))
    · intro i j
      rw [induce_adj]
      exact (hold (f i) (f j)).symm.trans (by rw [hf, hf, e.map_adj_iff])
  -- Rotate the cycle to put the new vertex first. The remaining vertices form an
  -- induced path in the original graph, and only its ends see the new vertex.
  obtain ⟨i, hi⟩ := he
  obtain _ | _ | n := n
  · omega
  · omega
  let d := e.comp (TauCeti.cycleGraphAddRightIso i).toEmbedding
  have hd : d 0 = none := by simpa [d] using hi
  choose f hf using fun j : Fin (n + 1) ↦ Option.ne_none_iff_exists.mp
    (fun hj : d j.succ = none ↦ Fin.succ_ne_zero j (d.injective (hj.trans hd.symm)))
  let F : pathGraph (n + 1) ↪g G :=
    { toFun := fun j ↦ f j
      inj' := fun j k hjk ↦ Fin.succ_injective _ (d.injective
        ((hf j).symm.trans ((congrArg some (Subtype.ext hjk)).trans (hf k))))
      map_rel_iff' := by
        intro j k
        refine (hold (f j) (f k)).symm.trans ?_
        rw [hf, hf, d.map_adj_iff, TauCeti.cycleGraph_adj_iff_val (by omega),
          pathGraph_adj]
        simp only [Fin.val_succ]
        omega }
  have hF (j : Fin (n + 1)) : F j ∈ X ↔ j = 0 ∨ j = Fin.last n := by
    refine (hnew (f j)).symm.trans ?_
    rw [← hd, hf, d.map_adj_iff, TauCeti.cycleGraph_adj_iff_val (by omega)]
    simp only [Fin.ext_iff, Fin.val_succ, Fin.val_zero, Fin.val_last, true_and]
    omega
  have hs (j) : F j ∈ S := (f j).property
  have hev := h.even_of_pathGraph F (by omega) ⟨hs _, (hF _).2 (.inl rfl)⟩
    ⟨hs _, (hF _).2 (.inr rfl)⟩ fun j hj hk ↦ ⟨hs j, fun hjX ↦ ((hF j).1 hjX).elim hj hk⟩
  exact Nat.not_even_iff_odd.mpr ho (hev.add even_two)

/-- Adjoining a vertex with neighbourhood `S ∩ X` to the Berge graph induced on `S`
preserves the Berge property if the pair `(S \ X, S ∩ X)` is balanced. -/
theorem IsBalanced.isBerge_of_adj_none (h : G.IsBalanced (S \ X) (S ∩ X))
    (hG : (G.induce S).IsBerge)
    {H : SimpleGraph (Option S)}
    (hold : ∀ u v : S, H.Adj (some u) (some v) ↔ G.Adj u v)
    (hnew : ∀ v : S, H.Adj none (some v) ↔ (v : V) ∈ X) : H.IsBerge := by
  rw [isBerge_def]
  intro n hn ho
  have hc : Gᶜ.IsBalanced (S \ Xᶜ) (S ∩ Xᶜ) := by
    simpa only [Set.sdiff_eq, compl_compl] using h.compl
  refine ⟨h.not_isIndContained_cycleGraph hG hold hnew hn ho,
    hc.not_isIndContained_cycleGraph ?_ ?_ ?_ hn ho⟩
  · rw [induce_compl]
    exact hG.compl
  · intro u v
    simp only [compl_adj, ne_eq, Option.some.injEq, Subtype.val_inj, hold]
  · intro v
    simp [compl_adj, hnew]

/-! ### Splitting the colours on one side of the separation -/

open scoped Finset

-- A clique containing the new vertex can contain at most ω(X) other vertices.
-- This leaves room to give the new vertex weight ω(G) - ω(X).
private theorem extension_weight_le [Finite V] {H : SimpleGraph (Option S)}
    (hold : ∀ u v : S, H.Adj (some u) (some v) ↔ G.Adj u v)
    (hnew : ∀ v : S, H.Adj none (some v) ↔ (v : V) ∈ X)
    (K : Finset (Option S)) (hK : H.IsClique K) :
    ∑ v ∈ K, v.elim (G.cliqueNum - (G.induce X).cliqueNum) (fun _ ↦ 1) ≤ G.cliqueNum := by
  classical
  let L := K.eraseNone.map (Function.Embedding.subtype (· ∈ S))
  have hL : G.IsClique L := by
    rw [Finset.coe_map]
    apply isClique_induce_iff.mp
    intro x hx y hy hne
    exact induce_adj.mpr ((hold x y).mp (hK (Finset.mem_eraseNone.mp hx)
      (Finset.mem_eraseNone.mp hy) (mt Option.some.inj hne)))
  have hsum : ∑ v ∈ K.erase none, v.elim (G.cliqueNum - (G.induce X).cliqueNum)
      (fun _ ↦ 1) = #L := by
    rw [← Finset.map_some_eraseNone, Finset.sum_map]
    simp [L]
  by_cases hn : none ∈ K
  · have hsub : (L : Set V) ⊆ X := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
      exact (hnew y).mp (hK hn (Finset.mem_eraseNone.mp hy) (Option.some_ne_none _).symm)
    have hcl : (G.induce X).IsNClique #L (L.subtype (· ∈ X)) := by
      rw [isNClique_induce_iff, Finset.subtype_map_of_mem fun x hx ↦ hsub hx]
      exact ⟨hL, rfl⟩
    have hle := hcl.isClique.card_le_cliqueNum
    rw [hcl.card_eq] at hle
    rw [← Finset.sum_erase_add _ _ hn, hsum, Option.elim_none]
    have := G.cliqueNum_induce_le X
    omega
  · rw [Finset.erase_eq_of_notMem hn] at hsum
    exact hsum.le.trans hL.card_le_cliqueNum

-- Give each vertex of S one of its covering colours. The colours of the new vertex
-- form a palette of size ω(G) - ω(X) avoided by every vertex of X.
private theorem IsMinimumImperfect.exists_palette (hG : G.IsMinimumImperfect)
    (hb : G.IsBalanced Xᶜ X) (hS : 1 < Sᶜ.ncard) :
    ∃ (P : Set (Fin G.cliqueNum)) (c : V → Fin G.cliqueNum),
      P.ncard = G.cliqueNum - (G.induce X).cliqueNum ∧
      (∀ x ∈ S, x ∈ X → c x ∉ P) ∧
      ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → c u ≠ c v := by
  classical
  have := hG.finite
  let H : SimpleGraph (Option S) := fromRel fun a b ↦
    match a, b with
    | some u, some v => G.Adj u v
    | none, some v => (v : V) ∈ X
    | _, _ => False
  have hold (u v : S) : H.Adj (some u) (some v) ↔ G.Adj u v := by
    simpa [H, fromRel_adj, G.adj_comm v u, ← Subtype.val_inj] using
      (fun h : G.Adj u v ↦ h.ne)
  have hnew (v : S) : H.Adj none (some v) ↔ (v : V) ∈ X := by simp [H, fromRel_adj]
  have hcard : Nat.card (Option S) < Nat.card V := by
    rw [Finite.card_option, Nat.card_coe_set_eq, ← Set.ncard_add_ncard_compl S]
    omega
  have hbS : G.IsBalanced (S \ X) (S ∩ X) := hb.mono (fun _ hx ↦ hx.2) Set.inter_subset_right
  have hp := hG.isPerfect_of_natCard_lt hcard
    (hbS.isBerge_of_adj_none (hG.isBerge.induce S) hold hnew)
  obtain ⟨I, hI, hcount⟩ := hp.exists_weighted_cover (extension_weight_le hold hnew)
  have hex (x : V) : ∃ i, ∀ hx : x ∈ S, some ⟨x, hx⟩ ∈ I i := by
    by_cases hx : x ∈ S
    · have hpos : 0 < {i | some ⟨x, hx⟩ ∈ I i}.ncard := by
        rw [hcount]
        exact Nat.zero_lt_one
      obtain ⟨i, hi⟩ := (Set.ncard_pos (Set.toFinite _)).mp hpos
      exact ⟨i, fun _ ↦ hi⟩
    · exact ⟨⟨0, lt_of_lt_of_le (by decide) hG.isMinimalImperfect.two_le_cliqueNum⟩,
        fun h ↦ (hx h).elim⟩
  choose c hc using hex
  refine ⟨{i | none ∈ I i}, c, hcount none, ?_, ?_⟩
  · intro x hx hxX hi
    exact hI _ hi (hc x hx) (Option.some_ne_none _).symm ((hnew _).mpr hxX)
  · intro x hx y hy hxy he
    have ha := (hold ⟨x, hx⟩ ⟨y, hy⟩).mpr hxy
    exact hI _ (hc x hx) (he.symm ▸ hc y hy) ha.ne ha

-- Every vertex complete to X must use a colour in P. Otherwise it would enlarge
-- a maximum clique of X inside a set coloured by only ω(X) colours.
private theorem IsMinimumImperfect.exists_clique_split (hG : G.IsMinimumImperfect)
    (hb : G.IsBalanced Xᶜ X) (hc : G.IsCompleteBetween X Y)
    (hsub : X ∪ Y ⊆ S) (hS : 1 < Sᶜ.ncard) :
    ∃ C : Set V, X ⊆ C ∧ Y ⊆ Cᶜ ∧ ∀ K : Set V, G.IsClique K → K ⊆ S →
      (K ⊆ C → K.ncard ≤ (G.induce X).cliqueNum) ∧
      (K ⊆ Cᶜ → K.ncard ≤ G.cliqueNum - (G.induce X).cliqueNum) := by
  have := hG.finite
  obtain ⟨P, c, hP, hX, hcol⟩ := hG.exists_palette hb hS
  let C := c ⁻¹' Pᶜ
  have hXC : X ⊆ C := fun _ hx ↦ hX _ (hsub (.inl hx)) hx
  have hPc : Pᶜ.ncard = (G.induce X).cliqueNum := by
    rw [Set.ncard_compl, Nat.card_fin, hP, Nat.sub_sub_self (G.cliqueNum_induce_le _)]
  have inj {K : Set V} (hK : G.IsClique K) (hs : K ⊆ S) : Set.InjOn c K :=
    fun _ hu _ hv he ↦ by_contra fun hne ↦ hcol _ (hs hu) _ (hs hv) (hK hu hv hne) he
  have bound {K : Set V} (hK : G.IsClique K) (hs : K ⊆ S) (hk : K ⊆ C) :
      K.ncard ≤ (G.induce X).cliqueNum :=
    (Set.ncard_le_ncard_of_injOn c (fun _ hx ↦ hk hx) (inj hK hs)).trans_eq hPc
  refine ⟨C, hXC, ?_, fun K hK hs ↦ ⟨bound hK hs, fun hk ↦ ?_⟩⟩
  · intro y hy hyC
    obtain ⟨K, hKX, hK, hcard⟩ := G.exists_isClique_subset_ncard_eq_cliqueNum_induce X
    have hKy : y ∉ K := fun h ↦ (hc (hKX h) hy).ne rfl
    have hle := bound (hK.insert (a := y) fun _ hz _ ↦ (hc (hKX hz) hy).symm)
      (Set.insert_subset (hsub (.inr hy)) (hKX.trans (Set.subset_union_left.trans hsub)))
      (Set.insert_subset hyC (hKX.trans hXC))
    rw [Set.ncard_insert_of_notMem hKy, hcard] at hle
    omega
  · refine (Set.ncard_le_ncard_of_injOn c ?_ (inj hK hs)).trans_eq hP
    exact fun _ hx ↦ by_contra (hk hx)

/-! ### Combining the two sides -/

/-- A partition is skew exactly when each side splits into two nonempty sets,
anticomplete to each other on the first side and complete to each other on the second. -/
theorem isSkewPartition_iff_exists_split :
    G.IsSkewPartition A B ↔ IsCompl A B ∧
      ∃ L R X Y : Set V, L.Nonempty ∧ R.Nonempty ∧ X.Nonempty ∧ Y.Nonempty ∧
        A = L ∪ R ∧ B = X ∪ Y ∧ Gᶜ.IsCompleteBetween L R ∧ G.IsCompleteBetween X Y := by
  constructor
  · intro h
    obtain ⟨L, R, hl, hr, hA, hLR⟩ :=
      not_preconnected_induce_iff_exists_split.mp h.not_preconnected_left
    obtain ⟨X, Y, hx, hy, hB, hXY⟩ :=
      not_preconnected_induce_iff_exists_split.mp h.not_preconnected_compl_right
    exact ⟨h.isCompl, L, R, X, Y, hl, hr, hx, hy, hA, hB, hLR, by simpa using hXY⟩
  · rintro ⟨hc, L, R, X, Y, hl, hr, hx, hy, hA, hB, hLR, hXY⟩
    exact ⟨hc, not_preconnected_induce_iff_exists_split.mpr ⟨L, R, hl, hr, hA, hLR⟩,
      not_preconnected_induce_iff_exists_split.mpr ⟨X, Y, hx, hy, hB, by simpa using hXY⟩⟩

variable {L R : Set V}

-- A singleton on this side would be the centre of a star cutset in the complement.
private theorem IsSkewPartition.nontrivial_left_of_union
    (h : G.IsSkewPartition (L ∪ R) B) (hG : G.IsMinimalImperfect)
    (hl : L.Nonempty) (hc : Gᶜ.IsCompleteBetween L R) : L.Nontrivial := by
  obtain ⟨x, hx⟩ := hl
  by_contra! hsub
  apply hG.compl.not_isStarCutset (L ∪ R)
  refine h.compl.isStarCutset (v := x) (.inl hx) fun y hy hne ↦ ?_
  exact hc hx (hy.resolve_left fun hyL ↦ hne (hsub hyL hx))

-- The two local choices agree on X ∪ Y. No clique can meet both L and R,
-- so each clique sees only one of the two choices.
private theorem IsBalancedSkewPartition.exists_clique_split
    (h : G.IsBalancedSkewPartition (L ∪ R) (X ∪ Y)) (hG : G.IsMinimumImperfect)
    (hl : L.Nonempty) (hr : R.Nonempty)
    (hLR : Gᶜ.IsCompleteBetween L R) (hXY : G.IsCompleteBetween X Y) :
    ∃ C : Set V, X ⊆ C ∧ Y ⊆ Cᶜ ∧ ∀ K : Set V, G.IsClique K →
      (K ⊆ C → K.ncard ≤ (G.induce X).cliqueNum) ∧
      (K ⊆ Cᶜ → K.ncard ≤ G.cliqueNum - (G.induce X).cliqueNum) := by
  have := hG.finite
  have hpart (x : V) : x ∉ L ∧ x ∉ R ↔ x ∈ X ∨ x ∈ Y := by
    simpa only [Set.mem_compl_iff, Set.mem_union, not_or] using
      Set.ext_iff.mp h.isCompl.compl_eq x
  have hd := Set.disjoint_left.mp hXY.disjoint
  have hb : G.IsBalanced Xᶜ X := by
    have he : Xᶜ = (L ∪ R) ∪ Y := by grind
    rw [he]
    exact h.toIsBalanced.union_left hXY
  have hL := h.toIsSkewPartition.nontrivial_left_of_union hG.isMinimalImperfect hl hLR
  have hR : R.Nontrivial := by
    have h' := h.toIsSkewPartition
    rw [Set.union_comm L R] at h'
    exact h'.nontrivial_left_of_union hG.isMinimalImperfect hr hLR.symm
  obtain ⟨D, hxD, hyD, hD⟩ := hG.exists_clique_split (S := Rᶜ) hb hXY (by grind)
    (by rw [compl_compl]; exact Set.one_lt_ncard_iff_nontrivial.mpr hR)
  obtain ⟨E, hxE, hyE, hE⟩ := hG.exists_clique_split (S := Lᶜ) hb hXY (by grind)
    (by rw [compl_compl]; exact Set.one_lt_ncard_iff_nontrivial.mpr hL)
  let C := (D ∩ Rᶜ) ∪ (E ∩ Lᶜ)
  refine ⟨C, by unfold C; grind, by unfold C; grind, fun K hK ↦ ?_⟩
  by_cases hs : K ⊆ Rᶜ
  · obtain ⟨h₁, h₂⟩ := hD K hK hs
    exact ⟨fun hk ↦ h₁ (by unfold C at hk; grind),
      fun hk ↦ h₂ (by unfold C at hk; grind)⟩
  · obtain ⟨y, hy, hyr⟩ := Set.not_subset.mp hs
    have hyR := Set.notMem_compl_iff.mp hyr
    have ht : K ⊆ Lᶜ := fun x hx hxl ↦
      (hLR hxl hyR).2 (hK hx hy (hLR hxl hyR).ne)
    obtain ⟨h₁, h₂⟩ := hE K hK ht
    exact ⟨fun hk ↦ h₁ (by unfold C at hk; grind),
      fun hk ↦ h₂ (by unfold C at hk; grind)⟩

/-- **Chudnovsky–Robertson–Seymour–Thomas, Theorem 1.5.** No minimum imperfect graph
admits a balanced skew partition. -/
theorem IsMinimumImperfect.not_isBalancedSkewPartition (hG : G.IsMinimumImperfect)
    (A B : Set V) : ¬G.IsBalancedSkewPartition A B := by
  intro h
  have := hG.finite
  obtain ⟨-, L, R, X, Y, hl, hr, hx, hy, rfl, rfl, hLR, hXY⟩ :=
    isSkewPartition_iff_exists_split.mp h.toIsSkewPartition
  obtain ⟨C, hX, hY, hbound⟩ := h.exists_clique_split hG hl hr hLR hXY
  -- Each part of the new partition is proper, hence perfect. Its size is bounded
  -- by its clique number times the independence number of the whole graph.
  have size {T : Set V} {k : ℕ} (ht : Tᶜ.Nonempty)
      (hk : ∀ K : Set V, G.IsClique K → K ⊆ T → K.ncard ≤ k) :
      T.ncard ≤ G.indepNum * k := by
    have hp := hG.isMinimalImperfect.isPerfect_induce ht.ssubset_univ.ne
    have hi : (G.induce T).indepNum ≤ G.indepNum := by
      rw [← cliqueNum_compl, ← induce_compl, ← cliqueNum_compl]
      exact Gᶜ.cliqueNum_induce_le T
    have hc : (G.induce T).cliqueNum ≤ k := by
      obtain ⟨K, hKT, hK, hcard⟩ := G.exists_isClique_subset_ncard_eq_cliqueNum_induce T
      exact hcard.ge.trans (hk K hK hKT)
    rw [← Nat.card_coe_set_eq]
    exact hp.natCard_le_indepNum_mul_cliqueNum.trans (Nat.mul_le_mul hi hc)
  have h₁ := size (hy.mono hY) fun K hK ↦ (hbound K hK).1
  have h₂ := size (T := Cᶜ) (by simpa using hx.mono hX) fun K hK ↦ (hbound K hK).2
  have hle := Nat.add_le_add h₁ h₂
  rw [Set.ncard_add_ncard_compl, ← Nat.mul_add,
    Nat.add_sub_of_le (G.cliqueNum_induce_le X)] at hle
  exact hG.isMinimalImperfect.indepNum_mul_cliqueNum_lt_natCard.not_ge hle

end SimpleGraph
