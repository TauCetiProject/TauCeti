/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ENat.Basic
public import TauCeti.Combinatorics.SimpleGraph.Chordal.Simplicial
public import TauCeti.Combinatorics.SimpleGraph.TreeDecomposition.Basic
import Mathlib.Data.Set.Subset
import TauCeti.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Combinatorics.SimpleGraph.Maps
import TauCeti.Data.ENat.LeastBound

/-!
# Treewidth

A graph has treewidth at most `k` when it has a tree decomposition over a finite tree in which
every bag has at most `k + 1` vertices. The treewidth is the least such `k`. It measures how far a
graph is from being a forest: edgeless graphs have treewidth `0`, forests have treewidth at most
`1`, and the complete graph on `n ≥ 1` vertices has treewidth `n - 1`.

Bounds are read as "at most `k + 1` vertices in each bag", which avoids subtraction. The bags are
finite and so is the tree, so an infinite graph has no such decomposition and its treewidth is `⊤`.

## Main definitions

* `SimpleGraph.HasTreewidthLE G k`: the graph `G` has treewidth at most `k`.
* `SimpleGraph.treewidth G`: the treewidth of `G`, in `ℕ∞`.

## Main results

* `SimpleGraph.HasTreewidthLE.card_le_of_isClique`: a clique of a graph of treewidth at most `k`
  has at most `k + 1` vertices.
* `SimpleGraph.HasTreewidthLE.of_isContained`: treewidth does not increase in subgraphs.
* `SimpleGraph.HasTreewidthLE.blowUp`: replacing every vertex by at most `q` vertices multiplies the
  size of the bags by at most `q`.
* `SimpleGraph.HasTreewidthLE.glue`: gluing two graphs along a clique preserves the bound.
* `SimpleGraph.HasTreewidthLE.induce_sup`: the same for the union of two graphs with a common
  clique.
* `SimpleGraph.HasTreewidthLE.of_induce_compl_singleton`: so does adding a vertex adjacent to a
  clique of at most `k` vertices.
* `SimpleGraph.treewidth_eq_top_iff`: the treewidth is `⊤` exactly for infinite graphs.
* `SimpleGraph.treewidth_top`: the treewidth of a complete graph.
* `SimpleGraph.treewidth_eq_zero_iff`: the finite graphs of treewidth `0` are the edgeless ones.
* `SimpleGraph.IsAcyclic.treewidth_le_one`: finite forests have treewidth at most `1`.

## References

* N. Robertson, P. D. Seymour, *Graph minors. II. Algorithmic aspects of tree-width*,
  J. Algorithms 7 (1986), 309–322.
* G. Joret, W. Lochet, M. T. Seweryn, *Edge separators for graphs excluding a minor*, §2, Fact 5.
-/

public section

namespace SimpleGraph

variable {V W ι : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {k l : ℕ}

/-- A graph has **treewidth at most `k`** when it has a tree decomposition over a finite tree in
which every bag has at most `k + 1` vertices. -/
def HasTreewidthLE (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (n : ℕ) (D : G.TreeDecomposition (Fin n)), ∀ i, (D.bag i).card ≤ k + 1

theorem hasTreewidthLE_iff : G.HasTreewidthLE k ↔
    ∃ (n : ℕ) (D : G.TreeDecomposition (Fin n)), ∀ i, (D.bag i).card ≤ k + 1 := Iff.rfl

/-- A tree decomposition over any finite node type bounds the treewidth. -/
theorem TreeDecomposition.hasTreewidthLE [Finite ι] (D : G.TreeDecomposition ι)
    (h : ∀ i, (D.bag i).card ≤ k + 1) : G.HasTreewidthLE k := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  exact ⟨n, D.reindex e, fun i ↦ by simpa using h _⟩

namespace HasTreewidthLE

theorem mono (h : G.HasTreewidthLE k) (hkl : k ≤ l) : G.HasTreewidthLE l := by
  obtain ⟨n, D, hD⟩ := h
  exact ⟨n, D, fun i ↦ (hD i).trans (by omega)⟩

/-- A clique of a graph of treewidth at most `k` has at most `k + 1` vertices. -/
theorem card_le_of_isClique (h : G.HasTreewidthLE k) {s : Finset V} (hs : G.IsClique s) :
    s.card ≤ k + 1 := by
  obtain ⟨n, D, hD⟩ := h
  obtain ⟨i, hi⟩ := D.exists_subset_bag_of_isClique hs
  exact (Finset.card_le_card hi).trans (hD i)

/-- A graph of bounded treewidth has finitely many vertices: they all lie in the finitely many
finite bags. -/
theorem finite (h : G.HasTreewidthLE k) : Finite V := by
  obtain ⟨n, D, -⟩ := h
  refine Set.finite_univ_iff.1 ((Set.finite_iUnion fun i ↦ (D.bag i).finite_toSet).subset ?_)
  exact fun v _ ↦ Set.mem_iUnion.2 (D.exists_mem_bag v)

/-- Treewidth does not increase in subgraphs: if `G` contains a copy of `H`, a bound on the
treewidth of `G` holds for `H`. -/
theorem of_isContained (h : G.HasTreewidthLE k) (hHG : H ⊑ G) : H.HasTreewidthLE k := by
  obtain ⟨n, D, hD⟩ := h
  obtain ⟨f⟩ := hHG
  exact ⟨n, D.comap f, fun i ↦ (D.card_bag_comap_le f i).trans (hD i)⟩

/-- **Blowing up a graph of bounded treewidth.** Let `f` be a map from the vertices of `G` to those
of `H` that sends the ends of every edge of `G` to equal or adjacent vertices, and whose fibres have
at most `q` elements. If `H` has treewidth at most `k`, then `G` has a tree decomposition whose bags
have at most `(k + 1) * q` vertices. -/
theorem blowUp (h : H.HasTreewidthLE k) {q : ℕ} {f : V → W} (hf : ∀ w, (f ⁻¹' {w}).encard ≤ q)
    (hadj : ∀ ⦃u v⦄, G.Adj u v → f u = f v ∨ H.Adj (f u) (f v)) (hl : (k + 1) * q ≤ l + 1) :
    G.HasTreewidthLE l := by
  obtain ⟨n, D, hD⟩ := h
  refine ⟨n, D.blowUp f (fun w ↦ Set.finite_of_encard_le_coe (hf w)) hadj, fun i ↦ ?_⟩
  exact (D.card_bag_blowUp_le fun w _ ↦ hf w).trans ((Nat.mul_le_mul_right q (hD i)).trans hl)

/-- **Gluing along a clique preserves bounds on the treewidth.** Let every vertex of `G` lie in `s`
or in `t` and every edge within `s` or within `t`, and let `s ∩ t` be a clique. If the subgraphs
induced on `s` and on `t` have treewidth at most `k`, so does `G`. -/
theorem glue {s t : Set V} (hs : (G.induce s).HasTreewidthLE k)
    (ht : (G.induce t).HasTreewidthLE k) (hst : s ∪ t = Set.univ)
    (hG : ∀ ⦃u v⦄, G.Adj u v → u ∈ s ∧ v ∈ s ∨ u ∈ t ∧ v ∈ t) (hclique : G.IsClique (s ∩ t)) :
    G.HasTreewidthLE k := by
  have := hs.finite
  have := ht.finite
  obtain ⟨m, D₁, hD₁⟩ := hs
  obtain ⟨n, D₂, hD₂⟩ := ht
  -- The clique `s ∩ t` lies in a bag on each side; join the trees at these bags.
  have key (r : Set V) [Finite r] (hr : G.IsClique r) (r' : Set V) {n : ℕ}
      (D : (G.induce r').TreeDecomposition (Fin n)) :
      ∃ i, ∀ v (hv : v ∈ r'), v ∈ r → ⟨v, hv⟩ ∈ D.bag i := by
    have hfin : (Subtype.val ⁻¹' r : Set r').Finite :=
      (Set.toFinite r).preimage Subtype.val_injective.injOn
    obtain ⟨i, hi⟩ := D.exists_subset_bag_of_isClique (s := hfin.toFinset) <|
      isClique_induce_iff.2 (hr.subset (by simp))
    exact ⟨i, fun v hv hvr ↦ hi (by simpa using hvr)⟩
  have : Finite ↥(s ∩ t) := Finite.Set.finite_inter_of_left s t
  obtain ⟨i, hi⟩ := key _ hclique s D₁
  obtain ⟨j, hj⟩ := key _ hclique t D₂
  refine (D₁.glue D₂ hst hG i j (fun v hv hv' ↦ hi v hv ⟨hv, hv'⟩)
    fun v hv hv' ↦ hj v hv ⟨hv', hv⟩).hasTreewidthLE ?_
  rintro (a | b)
  · simpa using hD₁ a
  · simpa using hD₂ b

/-- **Gluing two graphs along a common clique.** Let `G₁` and `G₂` be graphs on the same type whose
edges lie within `s` and within `t`, and let `s ∩ t` be a clique of both. If their subgraphs induced
on `s` and on `t` have treewidth at most `k`, so has the subgraph of `G₁ ⊔ G₂` induced on
`s ∪ t`. -/
theorem induce_sup {G₁ G₂ : SimpleGraph V} {s t : Set V} (hs : (G₁.induce s).HasTreewidthLE k)
    (ht : (G₂.induce t).HasTreewidthLE k) (h₁ : G₁.support ⊆ s) (h₂ : G₂.support ⊆ t)
    (hc₁ : G₁.IsClique (s ∩ t)) (hc₂ : G₂.IsClique (s ∩ t)) :
    ((G₁ ⊔ G₂).induce (s ∪ t)).HasTreewidthLE k := by
  have mem₁ {u v : V} (h : G₁.Adj u v) : u ∈ s ∧ v ∈ s := ⟨h₁ ⟨v, h⟩, h₁ ⟨u, h.symm⟩⟩
  have mem₂ {u v : V} (h : G₂.Adj u v) : u ∈ t ∧ v ∈ t := ⟨h₂ ⟨v, h⟩, h₂ ⟨u, h.symm⟩⟩
  have hs' : (((G₁ ⊔ G₂).induce (s ∪ t)).induce (Subtype.val ⁻¹' s)).HasTreewidthLE k := by
    refine hs.of_isContained <| isContained_iff_exists_le_comap.2
      ⟨⟨fun v ↦ ⟨v, v.property⟩, fun _ _ h ↦ by simpa [Subtype.ext_iff] using h⟩, ?_⟩
    rintro u v (h | h)
    exacts [h, hc₁ ⟨u.property, (mem₂ h).1⟩ ⟨v.property, (mem₂ h).2⟩ h.ne]
  have ht' : (((G₁ ⊔ G₂).induce (s ∪ t)).induce (Subtype.val ⁻¹' t)).HasTreewidthLE k := by
    refine ht.of_isContained <| isContained_iff_exists_le_comap.2
      ⟨⟨fun v ↦ ⟨v, v.property⟩, fun _ _ h ↦ by simpa [Subtype.ext_iff] using h⟩, ?_⟩
    rintro u v (h | h)
    exacts [hc₂ ⟨(mem₁ h).1, u.property⟩ ⟨(mem₁ h).2, v.property⟩ h.ne, h]
  refine hs'.glue ht' (Set.eq_univ_of_forall fun v ↦ v.property)
    (fun u v h ↦ h.imp mem₁ mem₂) (isClique_induce_iff.2 ?_)
  exact (hc₁.mono le_sup_left).subset (by rintro _ ⟨v, hv, rfl⟩; exact hv)

end HasTreewidthLE

/-- A graph on at most `k + 1` vertices has treewidth at most `k`. -/
theorem hasTreewidthLE_of_card_le [Finite V] (G : SimpleGraph V) (h : Nat.card V ≤ k + 1) :
    G.HasTreewidthLE k := by
  have := Fintype.ofFinite V
  exact (TreeDecomposition.oneBag G).hasTreewidthLE fun i ↦ by
    simpa [← Nat.card_eq_fintype_card] using h

/-- **Adding a vertex adjacent to a clique of at most `k` vertices preserves treewidth at most
`k`.** -/
theorem HasTreewidthLE.of_induce_compl_singleton {v : V} (h : (G.induce {v}ᶜ).HasTreewidthLE k)
    (hv : G.IsSimplicial v) (hcard : (G.neighborSet v).encard ≤ k) :
    G.HasTreewidthLE k := by
  have hfin : (insert v (G.neighborSet v)).Finite :=
    (Set.finite_of_encard_le_coe hcard).insert v
  have := hfin.to_subtype
  -- Glue the rest of the graph to the closed neighbourhood of `v`, which has at most `k + 1`
  -- vertices, along the neighbourhood.
  refine h.glue (t := insert v (G.neighborSet v)) (hasTreewidthLE_of_card_le _ ?_) ?_ ?_ ?_
  · have := (Set.encard_insert_le (G.neighborSet v) v).trans (add_le_add_left hcard 1)
    rw [Nat.card_coe_set_eq]
    rw [← hfin.cast_ncard_eq] at this
    exact_mod_cast this
  · ext w
    by_cases hw : w = v <;> simp [hw]
  · intro a b hab
    by_cases ha : a = v <;> by_cases hb : b = v
    · exact (hab.ne (ha.trans hb.symm)).elim
    · subst ha; simp_all
    · subst hb; simp_all [hab.symm]
    · simp [ha, hb]
  · exact (isSimplicial_def.1 hv).subset fun w hw ↦ hw.2.resolve_left hw.1

/-- If every nonempty set `s` of vertices of a finite graph contains a vertex whose neighbours in
`s` form a clique of at most `k` vertices, the graph has treewidth at most `k`: remove such
vertices one at a time. -/
theorem hasTreewidthLE_of_forall_exists_isSimplicial [Finite V]
    (h : ∀ s : Set V, s.Nonempty → ∃ v : s, (G.induce s).IsSimplicial v ∧
      ((G.induce s).neighborSet v).encard ≤ k) : G.HasTreewidthLE k := by
  suffices key : ∀ s : Set V, (G.induce s).HasTreewidthLE k from
    (key Set.univ).of_isContained ⟨(induceUnivIso G).symm.toCopy⟩
  intro s
  induction s using WellFoundedLT.induction with
  | ind s ih =>
  obtain rfl | hs := s.eq_empty_or_nonempty
  · exact hasTreewidthLE_of_card_le _ (by simp)
  obtain ⟨v, hv, hcard⟩ := h s hs
  refine HasTreewidthLE.of_induce_compl_singleton (v := v) ?_ hv hcard
  -- Inducing on `s` and then on the complement of `v` is inducing on `s \ {v}`.
  refine (ih (Subtype.val '' ({v}ᶜ : Set s)) ?_).of_isContained
    ⟨((Embedding.induce s).isoInduceImage _).toCopy⟩
  rw [Set.image_val_compl, Set.image_singleton]
  exact Set.sdiff_singleton_ssubset.2 v.property

/-- **Finite forests have treewidth at most `1`.** -/
theorem IsAcyclic.hasTreewidthLE_one [Finite V] (hG : G.IsAcyclic) : G.HasTreewidthLE 1 := by
  classical
  have := Fintype.ofFinite V
  refine hasTreewidthLE_of_forall_exists_isSimplicial fun s hs ↦ ?_
  have := hs.to_subtype
  obtain ⟨v, hv⟩ := (hG.induce s).exists_degree_le_one
  have hcard : ((G.induce s).neighborSet v).encard ≤ 1 := by
    rw [encard_neighborSet]
    exact_mod_cast hv
  exact ⟨v, .of_subsingleton (Set.encard_le_one_iff_subsingleton.1 hcard),
    mod_cast hcard⟩

/-! ### The treewidth as a number -/

/-- The **treewidth** of a graph: the least `k` for which it has a tree decomposition over a
finite tree with at most `k + 1` vertices in every bag. It is `⊤` for infinite graphs. -/
noncomputable def treewidth (G : SimpleGraph V) : ℕ∞ :=
  TauCeti.leastENatBound G.HasTreewidthLE

/-- The treewidth is at most `k` exactly when the graph has a tree decomposition over a finite
tree with at most `k + 1` vertices in every bag. -/
@[simp]
theorem treewidth_le_iff : G.treewidth ≤ k ↔ G.HasTreewidthLE k :=
  TauCeti.leastENatBound_le_iff_of_monotone (fun _ _ hkl h ↦ h.mono hkl) k

/-- The treewidth is `⊤` exactly for infinite graphs. -/
@[simp]
theorem treewidth_eq_top_iff : G.treewidth = ⊤ ↔ Infinite V := by
  rw [treewidth, TauCeti.leastENatBound_eq_top_iff, ← not_finite_iff_infinite, ← not_exists]
  exact not_congr ⟨fun ⟨_, h⟩ ↦ h.finite,
    fun _ ↦ ⟨_, hasTreewidthLE_of_card_le G (Nat.le_succ _)⟩⟩

/-- The treewidth is finite exactly for finite graphs. -/
theorem treewidth_ne_top_iff : G.treewidth ≠ ⊤ ↔ Finite V := by
  rw [Ne, treewidth_eq_top_iff, not_infinite_iff_finite]

/-- Treewidth does not increase in subgraphs. -/
theorem IsContained.treewidth_le (h : H ⊑ G) : H.treewidth ≤ G.treewidth :=
  TauCeti.leastENatBound_antitone fun _ hk ↦ HasTreewidthLE.of_isContained hk h

/-- Treewidth is monotone in the edges. -/
theorem treewidth_mono : Monotone (treewidth : SimpleGraph V → ℕ∞) :=
  fun _ _ h ↦ (IsContained.of_le h).treewidth_le

/-- Isomorphic graphs have the same treewidth. -/
theorem Iso.treewidth_eq (e : G ≃g H) : G.treewidth = H.treewidth :=
  (IsContained.treewidth_le ⟨e.toCopy⟩).antisymm (IsContained.treewidth_le ⟨e.symm.toCopy⟩)

/-- A clique has at most one vertex more than the treewidth. -/
theorem IsClique.card_le_treewidth_add_one {s : Finset V} (hs : G.IsClique s) :
    (s.card : ℕ∞) ≤ G.treewidth + 1 := by
  obtain h | h := eq_or_ne G.treewidth ⊤
  · simp [h]
  · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 h
    rw [← hk]
    exact_mod_cast (treewidth_le_iff.1 hk.ge).card_le_of_isClique hs

/-- A graph with an edge has treewidth at least `1`. -/
theorem Adj.one_le_treewidth {u v : V} (h : G.Adj u v) : 1 ≤ G.treewidth := by
  classical
  have hs : G.IsClique ({u, v} : Finset V) := by simpa using fun _ ↦ h
  have := hs.card_le_treewidth_add_one
  rw [Finset.card_pair h.ne] at this
  exact (ENat.add_le_add_iff_right ENat.one_ne_top).1 (by simpa [one_add_one_eq_two] using this)

/-- The treewidth is at most the number of vertices minus one. -/
theorem treewidth_le_card_sub_one (G : SimpleGraph V) : G.treewidth ≤ ENat.card V - 1 := by
  cases finite_or_infinite V
  · rw [ENat.card_eq_coe_natCard, ← Nat.cast_one, ← ENat.natCast_sub, treewidth_le_iff]
    exact hasTreewidthLE_of_card_le G (by omega)
  · simp

/-- **The complete graph on `n ≥ 1` vertices has treewidth `n - 1`.** By truncated subtraction the
complete graph on no vertices has treewidth `0`, and an infinite one has treewidth `⊤`. -/
@[simp]
theorem treewidth_top : (⊤ : SimpleGraph V).treewidth = ENat.card V - 1 := by
  refine (treewidth_le_card_sub_one _).antisymm ?_
  cases finite_or_infinite V
  · have := Fintype.ofFinite V
    have h := IsClique.card_le_treewidth_add_one (G := (⊤ : SimpleGraph V)) (s := .univ) (.top _)
    rw [Finset.card_univ] at h
    rw [ENat.card_eq_coe_fintype_card]
    exact tsub_le_iff_right.2 h
  · simp [treewidth_eq_top_iff.2 ‹_›]

/-- A finite graph has treewidth `0` exactly when it has no edges. -/
@[simp]
theorem treewidth_eq_zero_iff [Finite V] : G.treewidth = 0 ↔ G = ⊥ := by
  refine ⟨fun h ↦ eq_bot_iff_forall_not_adj.2 fun u v huv ↦ ?_, ?_⟩
  · simpa [h] using huv.one_le_treewidth
  · rintro rfl
    refine TauCeti.leastENatBound_eq_zero_iff.2
      (hasTreewidthLE_of_forall_exists_isSimplicial fun s ⟨v, hv⟩ ↦ ⟨⟨v, hv⟩, ?_⟩)
    simp [isSimplicial_def]

/-- **Finite forests have treewidth at most `1`.** -/
theorem IsAcyclic.treewidth_le_one [Finite V] (hG : G.IsAcyclic) : G.treewidth ≤ 1 := by
  rw [← Nat.cast_one, treewidth_le_iff]
  exact hG.hasTreewidthLE_one

/-- A finite forest with an edge has treewidth `1`. -/
theorem IsAcyclic.treewidth_eq_one [Finite V] (hG : G.IsAcyclic) (h : G ≠ ⊥) :
    G.treewidth = 1 := by
  obtain ⟨u, v, huv⟩ := ne_bot_iff_exists_adj.1 h
  exact hG.treewidth_le_one.antisymm huv.one_le_treewidth

end SimpleGraph
