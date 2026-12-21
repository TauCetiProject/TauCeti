/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# The Prüfer correspondence and Cayley's formula

On a finite vertex type `V` with `n ≥ 2` elements, the trees correspond bijectively to the
sequences `Fin (n - 2) → V`, in such a way that every vertex occurs in the sequence of a tree one
time fewer than its degree in the tree. Counting the sequences gives Cayley's formula: there are
`n ^ (n - 2)` trees on `V`.

The bijection is assembled fibre by fibre. For `k : V → ℕ`, the trees in which every vertex `v`
has degree `k v + 1` and the sequences of length `n - 2` in which every vertex `v` occurs `k v`
times are equally many. Both counts obey the same recursion: if `k ℓ = 0`, then `ℓ` is a leaf of
every such tree, and deleting it leaves a tree on the other `n - 1` vertices in which the
neighbour `u` of `ℓ` has lost one degree; on the side of sequences, the first entry `u` is removed.
So both counts are sums over `u` of the counts for `{ℓ}ᶜ` and `k` lowered by one at `u`. If no
`k ℓ` vanishes, both counts are `0`: a tree has a leaf, and the entries of a sequence of length
`n - 2` cannot be spread so that each of the `n` vertices occurs at least once.

## Main statements

* `SimpleGraph.exists_equiv_isTree_pruferCode`: the **Prüfer correspondence**. For `2 ≤ n`, there
  is a bijection from the trees on `V` to the sequences `Fin (n - 2) → V` under which every vertex
  occurs in the image of a tree one time fewer than its degree.
* `SimpleGraph.card_isTree`: **Cayley's formula**. A nonempty finite type with `n` elements
  carries `n ^ (n - 2)` trees.

## References

* Mitchel T. Keller and William T. Trotter, *Applied Combinatorics*, 2017, §5.6, Theorem 5.39.
* Martin Aigner and Günter M. Ziegler, *Proofs from THE BOOK*, sixth edition, Springer, 2018,
  chapter *Cayley's formula for the number of trees*, the proof by recursion, which counts the
  trees with prescribed degrees by deleting a leaf.
-/

public section

namespace SimpleGraph

variable {V : Type*}

/-! ### Deleting and adding a leaf -/

section Leaf

variable {ℓ u : V}

/-- The vertex `ℓ` has no neighbour in a graph spanned by a graph on `{ℓ}ᶜ`. -/
private theorem not_adj_spanningCoe_compl_singleton (T : SimpleGraph ({ℓ}ᶜ : Set V)) (x : V) :
    ¬T.spanningCoe.Adj ℓ x := by
  intro h
  rw [map_adj] at h
  obtain ⟨a, b, -, ha, -⟩ := h
  exact a.property ha

private theorem spanningCoe_compl_singleton_adj {T : SimpleGraph ({ℓ}ᶜ : Set V)}
    {a b : ({ℓ}ᶜ : Set V)} : T.spanningCoe.Adj a b ↔ T.Adj a b :=
  map_adj_apply (f := Function.Embedding.subtype _)

/-- Adding the edge `ℓu` to a graph spanned by a graph on `{ℓ}ᶜ` makes `u` the only neighbour of
`ℓ`. -/
private theorem neighborSet_spanningCoe_sup_edge (hu : u ≠ ℓ) (T : SimpleGraph ({ℓ}ᶜ : Set V)) :
    (T.spanningCoe ⊔ edge ℓ u).neighborSet ℓ = {u} := by
  ext x
  simp only [mem_neighborSet, sup_adj, edge_adj, Set.mem_singleton_iff,
    not_adj_spanningCoe_compl_singleton T x, false_or]
  grind

/-- Deleting a vertex `ℓ` and adding it back as a leaf at `u` recovers the graph when `u` was
the only neighbour of `ℓ`. -/
private theorem spanningCoe_induce_sup_edge {T : SimpleGraph V} (hℓ : T.neighborSet ℓ = {u}) :
    (T.induce ({ℓ}ᶜ : Set V)).spanningCoe ⊔ edge ℓ u = T := by
  have hadj : ∀ x, T.Adj ℓ x ↔ x = u := fun x => by
    rw [← mem_neighborSet, hℓ, Set.mem_singleton_iff]
  ext x y
  simp only [sup_adj, edge_adj, map_adj, comap_adj, Function.Embedding.coe_subtype,
    Subtype.exists, Set.mem_compl_singleton_iff]
  constructor
  · rintro (⟨a, -, b, -, h, rfl, rfl⟩ | ⟨(⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), -⟩)
    · exact h
    · exact (hadj _).2 rfl
    · exact ((hadj _).2 rfl).symm
  · intro h
    by_cases hx : x = ℓ
    · subst hx
      exact Or.inr ⟨Or.inl ⟨rfl, (hadj y).1 h⟩, h.ne⟩
    by_cases hy : y = ℓ
    · subst hy
      exact Or.inr ⟨Or.inr ⟨(hadj x).1 h.symm, rfl⟩, h.ne⟩
    exact Or.inl ⟨x, hx, y, hy, h, rfl, rfl⟩

/-- Adding a leaf `ℓ` to a graph on `{ℓ}ᶜ` and deleting it again gives back the graph. -/
private theorem induce_spanningCoe_sup_edge (T : SimpleGraph ({ℓ}ᶜ : Set V)) :
    (T.spanningCoe ⊔ edge ℓ u).induce ({ℓ}ᶜ : Set V) = T := by
  ext a b
  simp only [comap_adj, Function.Embedding.coe_subtype, sup_adj, edge_adj,
    spanningCoe_compl_singleton_adj]
  have ha : (a : V) ≠ ℓ := a.property
  have hb : (b : V) ≠ ℓ := b.property
  grind

/-- Deleting a leaf of a tree leaves a tree. -/
private theorem IsTree.induce_compl_singleton {T : SimpleGraph V} (hT : T.IsTree)
    (hℓ : T.neighborSet ℓ = {u}) : (T.induce ({ℓ}ᶜ : Set V)).IsTree := by
  have : Fintype (T.neighborSet ℓ) :=
    (hℓ ▸ Set.finite_singleton u : (T.neighborSet ℓ).Finite).fintype
  refine ⟨hT.connected.induce_compl_singleton_of_degree_eq_one ?_, hT.isAcyclic.induce _⟩
  rw [← ncard_neighborSet, hℓ, Set.ncard_singleton]

/-- Adding a leaf `ℓ` at `u` to a tree on `{ℓ}ᶜ` gives a tree. -/
private theorem IsTree.spanningCoe_sup_edge [Finite V] (hu : u ≠ ℓ)
    {T : SimpleGraph ({ℓ}ᶜ : Set V)} (hT : T.IsTree) : (T.spanningCoe ⊔ edge ℓ u).IsTree := by
  rw [isTree_iff_connected_and_card]
  refine ⟨(connected_iff_exists_forall_reachable _).2 ⟨u, fun w => ?_⟩, ?_⟩
  · by_cases hw : w = ℓ
    · subst hw
      exact Adj.reachable (by simp [edge_adj, hu])
    · exact ((hT.connected ⟨u, hu⟩ ⟨w, hw⟩).map
        (Embedding.map (Function.Embedding.subtype _) T).toHom).mono le_sup_left
  · have hnot : s(ℓ, u) ∉ T.spanningCoe.edgeSet := fun h =>
      not_adj_spanningCoe_compl_singleton T u h
    rw [Nat.card_coe_set_eq, edgeSet_sup, edgeSet_edge_of_ne hu.symm, Set.union_singleton,
      Set.ncard_insert_of_notMem hnot, edgeSet_map,
      Set.ncard_image_of_injective _ (Function.Embedding.subtype _).sym2Map.injective,
      hT.ncard_edgeSet_add_one, Nat.card_coe_set_eq, add_comm,
      ← Set.ncard_singleton ℓ, Set.ncard_add_ncard_compl]

/-- Deleting a leaf `ℓ` whose neighbour is `u` lowers the degree of `u` by one and keeps the
other degrees. -/
private theorem ncard_neighborSet_induce_compl_singleton [Finite V] [DecidableEq V]
    {T : SimpleGraph V} (hℓ : T.neighborSet ℓ = {u}) (w : ({ℓ}ᶜ : Set V)) :
    ((T.induce ({ℓ}ᶜ : Set V)).neighborSet w).ncard + (if (w : V) = u then 1 else 0) =
      (T.neighborSet w).ncard := by
  have himage : Subtype.val '' (T.induce ({ℓ}ᶜ : Set V)).neighborSet w =
      T.neighborSet w \ {ℓ} := by
    ext x
    simp only [Set.mem_image, mem_neighborSet, comap_adj, Function.Embedding.coe_subtype,
      Subtype.exists, Set.mem_compl_singleton_iff, exists_and_right, exists_eq_right,
      Set.mem_sdiff, Set.mem_singleton_iff]
    tauto
  have hmem : ℓ ∈ T.neighborSet w ↔ (w : V) = u := by
    rw [mem_neighborSet, adj_comm, ← mem_neighborSet, hℓ, Set.mem_singleton_iff, eq_comm]
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himage]
  split_ifs with h
  · exact Set.ncard_sdiff_singleton_add_one (hmem.2 h)
  · rw [Set.sdiff_singleton_eq_self (mt hmem.1 h), add_zero]

/-- The trees on `V` in which `ℓ` is a leaf with neighbour `u` correspond to the trees on
`{ℓ}ᶜ`, by deleting `ℓ`. -/
private def leafEquiv [Finite V] (hu : u ≠ ℓ) :
    {T : SimpleGraph V // T.IsTree ∧ T.neighborSet ℓ = {u}} ≃
      {T : SimpleGraph ({ℓ}ᶜ : Set V) // T.IsTree} where
  toFun T := ⟨T.val.induce _, T.property.1.induce_compl_singleton T.property.2⟩
  invFun T := ⟨T.val.spanningCoe ⊔ edge ℓ u, T.property.spanningCoe_sup_edge hu,
    neighborSet_spanningCoe_sup_edge hu T.val⟩
  left_inv T := Subtype.ext (spanningCoe_induce_sup_edge T.property.2)
  right_inv T := Subtype.ext (induce_spanningCoe_sup_edge T.val)

end Leaf

/-! ### The two recursions -/

section Count

variable [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- If every vertex occurs in a sequence, the sequence has at least as many entries as there are
vertices. -/
private theorem card_count_eq_zero {m : ℕ} (hm : m < Fintype.card V) {k : V → ℕ}
    (hk : ∀ v, k v ≠ 0) : Nat.card {f : Fin m → V // ∀ v, {i | f i = v}.ncard = k v} = 0 := by
  have : IsEmpty {f : Fin m → V // ∀ v, {i | f i = v}.ncard = k v} := by
    refine ⟨fun f => ?_⟩
    have hsum : ∑ v, {i | f.val i = v}.ncard = m := by
      classical
      simp only [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
      convert (Finset.card_eq_sum_card_fiberwise (f := f.val) (fun _ _ => Finset.mem_univ _)).symm
      rw [Finset.card_univ, Fintype.card_fin]
    simp only [f.property] at hsum
    have : ∑ _v : V, 1 ≤ ∑ v, k v :=
      Finset.sum_le_sum fun v _ => Nat.one_le_iff_ne_zero.2 (hk v)
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at this
    omega
  exact Nat.card_of_isEmpty

omit [Fintype V] in
/-- Prepending `u` to a sequence adds one occurrence of `u`. -/
private theorem ncard_setOf_cons_eq {m : ℕ} (u : V) (g : Fin m → V) (v : V) :
    {i | (Fin.cons u g : Fin (m + 1) → V) i = v}.ncard =
      {i | g i = v}.ncard + if v = u then 1 else 0 := by
  simp only [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, Finset.card_filter,
    Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  rw [add_comm]
  simp [eq_comm]

/-- Sorting the sequences of length `m + 1` by their first entry. -/
private theorem card_count_succ (m : ℕ) (k : V → ℕ) :
    Nat.card {f : Fin (m + 1) → V // ∀ v, {i | f i = v}.ncard = k v} =
      ∑ u, Nat.card {g : Fin m → V //
        ∀ v, {i | g i = v}.ncard + (if v = u then 1 else 0) = k v} := by
  rw [← Nat.card_sigma]
  refine Nat.card_congr (((Fin.consEquiv fun _ => V).symm.subtypeEquiv fun f => ?_).trans
    (Equiv.subtypeProdEquivSigmaSubtype fun (u : V) (g : Fin m → V) =>
      ∀ v, {i | g i = v}.ncard + (if v = u then 1 else 0) = k v))
  conv_lhs => rw [← (Fin.consEquiv fun _ => V).apply_symm_apply f]
  simp only [Fin.consEquiv_apply, ncard_setOf_cons_eq]

omit [Fintype V] [DecidableEq V] in
/-- A sequence in which `ℓ` does not occur is a sequence in `{ℓ}ᶜ`. -/
private theorem card_count_compl_singleton {m : ℕ} {ℓ : V} (c : V → ℕ) (hc : c ℓ = 0) :
    Nat.card {g : Fin m → V // ∀ v, {i | g i = v}.ncard = c v} =
      Nat.card {g : Fin m → ({ℓ}ᶜ : Set V) // ∀ w, {i | g i = w}.ncard = c w} := by
  have hval (g : Fin m → ({ℓ}ᶜ : Set V)) (w : ({ℓ}ᶜ : Set V)) :
      {i | (g i : V) = w} = {i | g i = w} := by
    ext i
    simp [Subtype.ext_iff]
  have hne (g : Fin m → V) (hg : {i | g i = ℓ}.ncard = 0) (i : Fin m) : g i ≠ ℓ := fun h =>
    Set.notMem_empty i (((Set.ncard_eq_zero (Set.toFinite _)).1 hg).subset
      (show i ∈ {i | g i = ℓ} from h))
  refine Nat.card_congr
    ({ toFun g := ⟨fun i => ⟨g.val i, hne g.val ((g.property ℓ).trans hc) i⟩, fun w => ?_⟩
       invFun g := ⟨fun i => g.val i, fun v => ?_⟩
       left_inv g := rfl
       right_inv g := rfl } :
      {g : Fin m → V // ∀ v, {i | g i = v}.ncard = c v} ≃
        {g : Fin m → ({ℓ}ᶜ : Set V) // ∀ w, {i | g i = w}.ncard = c w})
  · rw [← g.property w, ← hval]
  · by_cases hv : v = ℓ
    · subst hv
      rw [hc, Set.ncard_eq_zero]
      exact Set.eq_empty_of_forall_notMem fun i h => (g.val i).property h
    · rw [hval g ⟨v, hv⟩, g.property]

omit [DecidableEq V] in
/-- Sorting the trees in which `ℓ` is a leaf by the neighbour of `ℓ`. -/
private theorem card_isTree_eq_sum {ℓ : V} (k : V → ℕ) (hk : k ℓ = 0) :
    Nat.card {T : SimpleGraph V // T.IsTree ∧ ∀ v, (T.neighborSet v).ncard = k v + 1} =
      ∑ u, Nat.card {T : SimpleGraph V //
        (T.IsTree ∧ ∀ v, (T.neighborSet v).ncard = k v + 1) ∧ T.Adj ℓ u} := by
  set P := fun T : SimpleGraph V => T.IsTree ∧ ∀ v, (T.neighborSet v).ncard = k v + 1
  have hleaf (T : {T // P T}) : ∃ u, T.val.neighborSet ℓ = {u} :=
    Set.ncard_eq_one.1 ((T.property.2 ℓ).trans (by rw [hk]))
  choose N hN using hleaf
  rw [← Nat.card_sigma, ← Nat.card_congr (Equiv.sigmaFiberEquiv N)]
  refine Nat.card_congr (Equiv.sigmaCongrRight fun u =>
    (Equiv.subtypeSubtypeEquivSubtypeInter P (fun T => T.Adj ℓ u)).symm.trans ?_).symm
  refine (Equiv.subtypeEquivRight fun T => ?_).symm
  rw [← mem_neighborSet, hN, Set.mem_singleton_iff, eq_comm]

omit [Fintype V] in
/-- The trees in which `ℓ` is a leaf with neighbour `u` correspond to the trees on `{ℓ}ᶜ` in which
`u` has one neighbour fewer. -/
private theorem card_isTree_adj_eq [Finite V] {ℓ u : V} (hu : u ≠ ℓ) (k : V → ℕ) (hk : k ℓ = 0) :
    Nat.card {T : SimpleGraph V //
        (T.IsTree ∧ ∀ v, (T.neighborSet v).ncard = k v + 1) ∧ T.Adj ℓ u} =
      Nat.card {T : SimpleGraph ({ℓ}ᶜ : Set V) // T.IsTree ∧
        ∀ w : ({ℓ}ᶜ : Set V), (T.neighborSet w).ncard + (if (w : V) = u then 1 else 0) =
          k w + 1} := by
  have hiff (T : SimpleGraph V) : ((T.IsTree ∧ ∀ v, (T.neighborSet v).ncard = k v + 1) ∧
      T.Adj ℓ u) ↔ (T.IsTree ∧ T.neighborSet ℓ = {u}) ∧
        ∀ w : ({ℓ}ᶜ : Set V), (T.neighborSet w).ncard = k w + 1 := by
    constructor
    · rintro ⟨⟨hT, hdeg⟩, hadj⟩
      obtain ⟨a, ha⟩ := Set.ncard_eq_one.1 ((hdeg ℓ).trans (by rw [hk]))
      have hau : u = a := by
        rw [← Set.mem_singleton_iff, ← ha]
        exact hadj
      exact ⟨⟨hT, hau ▸ ha⟩, fun w => hdeg w⟩
    · rintro ⟨⟨hT, hℓ⟩, hdeg⟩
      refine ⟨⟨hT, fun v => ?_⟩, by rw [← mem_neighborSet, hℓ]; rfl⟩
      by_cases hv : v = ℓ
      · subst hv
        rw [hℓ, Set.ncard_singleton, hk]
      · exact hdeg ⟨v, hv⟩
  refine Nat.card_congr ((Equiv.subtypeEquivRight hiff).trans <|
    (Equiv.subtypeSubtypeEquivSubtypeInter _ _).symm.trans <|
      ((leafEquiv hu).subtypeEquiv fun T => forall_congr' fun w => ?_).trans <|
        Equiv.subtypeSubtypeEquivSubtypeInter _ _)
  rw [← ncard_neighborSet_induce_compl_singleton T.property.2 w]
  rfl

end Count

/-! ### Counting trees with prescribed degrees -/

/-- On a type with two elements, the complete graph is the only graph in which every vertex has
one neighbour, and it is a tree. -/
private theorem isTree_and_forall_ncard_neighborSet_eq_one_iff [Fintype V]
    (hV : Fintype.card V = 2) (T : SimpleGraph V) :
    (T.IsTree ∧ ∀ v, (T.neighborSet v).ncard = 1) ↔ T = ⊤ := by
  have hcompl (v : V) : ({v}ᶜ : Set V).ncard = 1 := by
    have := Set.ncard_add_ncard_compl {v}
    rw [Set.ncard_singleton, Nat.card_eq_fintype_card, hV] at this
    omega
  constructor
  · rintro ⟨-, hdeg⟩
    ext x y
    refine ⟨Adj.ne, fun hxy => ?_⟩
    obtain ⟨a, ha⟩ := Set.ncard_eq_one.1 (hdeg x)
    have hax : a ≠ x := (show T.Adj x a by rw [← mem_neighborSet, ha]; rfl).ne'
    obtain ⟨b, hb⟩ := Set.ncard_eq_one.1 (hcompl x)
    have hya : y = a := by
      have hy : y ∈ ({x}ᶜ : Set V) := hxy.symm
      have ha' : a ∈ ({x}ᶜ : Set V) := hax
      rw [hb] at hy ha'
      exact hy.trans ha'.symm
    rw [← mem_neighborSet, ha, hya]
    rfl
  · rintro rfl
    have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
    refine ⟨⟨connected_top, IsAcyclic.of_card_le_two ?_⟩, fun v => ?_⟩
    · rw [ENat.card_eq_coe_fintype_card, hV]
      rfl
    · rw [neighborSet_top, hcompl]

/-- On a type with two elements, the trees in which every vertex `v` has degree `k v + 1` are as
many as the empty sequences in which every vertex `v` occurs `k v` times: one if `k = 0`, none
otherwise. -/
private theorem card_isTree_eq_card_count_of_card_eq_two [Fintype V]
    (hV : Fintype.card V = 2) (k : V → ℕ) :
    Nat.card {T : SimpleGraph V // T.IsTree ∧ ∀ v, (T.neighborSet v).ncard = k v + 1} =
      Nat.card {f : Fin 0 → V // ∀ v, {i | f i = v}.ncard = k v} := by
  have hseq (f : Fin 0 → V) (v : V) : {i | f i = v}.ncard = 0 := by
    rw [Set.ncard_eq_zero]
    exact Set.eq_empty_of_isEmpty _
  by_cases hk : ∀ v, k v = 0
  · simp only [hk, zero_add, isTree_and_forall_ncard_neighborSet_eq_one_iff hV, hseq,
      implies_true]
    rw [Nat.card_unique, eq_comm, Nat.card_eq_one_iff_unique]
    exact ⟨⟨fun f g => Subtype.ext (Subsingleton.elim _ _)⟩, ⟨⟨finZeroElim, trivial⟩⟩⟩
  · obtain ⟨v, hv⟩ := not_forall.1 hk
    have : IsEmpty {f : Fin 0 → V // ∀ v, {i | f i = v}.ncard = k v} :=
      ⟨fun f => hv ((f.property v).symm.trans (hseq f.val v))⟩
    -- A vertex has at most one neighbour, so its degree is `1`.
    have : IsEmpty {T : SimpleGraph V // T.IsTree ∧
        ∀ v, (T.neighborSet v).ncard = k v + 1} := by
      refine ⟨fun T => hv ?_⟩
      have hle : (T.val.neighborSet v).ncard ≤ ({v}ᶜ : Set V).ncard :=
        Set.ncard_le_ncard fun w (h : T.val.Adj v w) => h.ne.symm
      have := Set.ncard_add_ncard_compl {v}
      rw [Set.ncard_singleton, Nat.card_eq_fintype_card, hV] at this
      have := T.property.2 v
      omega
    rw [Nat.card_of_isEmpty, Nat.card_of_isEmpty]

/-- If no `k v` vanishes, no tree on a nontrivial finite type has every degree `k v + 1`: a tree
has a leaf. -/
private theorem card_isTree_eq_zero [Finite V] [Nontrivial V] {k : V → ℕ} (hk : ∀ v, k v ≠ 0) :
    Nat.card {T : SimpleGraph V // T.IsTree ∧ ∀ v, (T.neighborSet v).ncard = k v + 1} = 0 := by
  classical
  have := Fintype.ofFinite V
  have : IsEmpty {T : SimpleGraph V // T.IsTree ∧ ∀ v, (T.neighborSet v).ncard = k v + 1} := by
    refine ⟨fun T => ?_⟩
    obtain ⟨v, hv⟩ := T.property.1.exists_vert_degree_one_of_nontrivial
    have := T.property.2 v
    rw [ncard_neighborSet, hv] at this
    exact hk v (by omega)
  exact Nat.card_of_isEmpty

/-- The step of the recursion at a neighbour `u` of the leaf `ℓ`: if the trees on `{ℓ}ᶜ` and the
sequences of length `n` in `{ℓ}ᶜ` are counted alike for all degrees, then the trees on `V` in
which `ℓ` is a leaf with neighbour `u` are as many as the sequences of length `n + 1` that start
with `u`. -/
private theorem card_isTree_adj_eq_card_count [Fintype V] [DecidableEq V] {n : ℕ} {ℓ u : V}
    (hu : u ≠ ℓ) (hs : Fintype.card ({ℓ}ᶜ : Set V) = n + 2) (k : V → ℕ) (hℓ : k ℓ = 0)
    (ih : ∀ k : ({ℓ}ᶜ : Set V) → ℕ,
      Nat.card {T : SimpleGraph ({ℓ}ᶜ : Set V) // T.IsTree ∧
        ∀ w, (T.neighborSet w).ncard = k w + 1} =
        Nat.card {f : Fin n → ({ℓ}ᶜ : Set V) // ∀ w, {i | f i = w}.ncard = k w}) :
    Nat.card {T : SimpleGraph V //
        (T.IsTree ∧ ∀ v, (T.neighborSet v).ncard = k v + 1) ∧ T.Adj ℓ u} =
      Nat.card {g : Fin n → V // ∀ v, {i | g i = v}.ncard + (if v = u then 1 else 0) = k v} := by
  classical
  rw [card_isTree_adj_eq hu k hℓ]
  have : Nontrivial ({ℓ}ᶜ : Set V) := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  by_cases hku : k u = 0
  · -- `u` would be isolated in the tree on `{ℓ}ᶜ`, and cannot occur in the sequence.
    have : IsEmpty {T : SimpleGraph ({ℓ}ᶜ : Set V) // T.IsTree ∧
        ∀ w : ({ℓ}ᶜ : Set V), (T.neighborSet w).ncard + (if (w : V) = u then 1 else 0) =
          k w + 1} := by
      refine ⟨fun T => ?_⟩
      have h1 : 0 < (T.val.neighborSet ⟨u, hu⟩).ncard := by
        rw [ncard_neighborSet]
        exact T.property.1.connected.preconnected.degree_pos_of_nontrivial _
      have h2 := T.property.2 ⟨u, hu⟩
      simp only [ite_true, hku] at h2
      omega
    have : IsEmpty {g : Fin n → V //
        ∀ v, {i | g i = v}.ncard + (if v = u then 1 else 0) = k v} :=
      ⟨fun g => by simpa [hku] using g.property u⟩
    rw [Nat.card_of_isEmpty, Nat.card_of_isEmpty]
  -- Otherwise both sides are the counts for `{ℓ}ᶜ` and `k` lowered by one at `u`.
  have hlower {x c : ℕ} (w : V) :
      x + (if w = u then 1 else 0) = k w + c ↔ x = (k w - if w = u then 1 else 0) + c := by
    split_ifs with h
    · subst h
      omega
    · simp
  have hlower₀ {x : ℕ} (w : V) :
      x + (if w = u then 1 else 0) = k w ↔ x = k w - if w = u then 1 else 0 :=
    hlower (c := 0) w
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun T : SimpleGraph ({ℓ}ᶜ : Set V) =>
      and_congr_right fun _ => forall_congr' fun w : ({ℓ}ᶜ : Set V) => hlower (c := 1) (w : V)),
    Nat.card_congr (Equiv.subtypeEquivRight fun g : Fin n → V =>
      forall_congr' fun v => hlower₀ v),
    card_count_compl_singleton (fun v => k v - if v = u then 1 else 0)
      (by rw [hℓ, Nat.zero_sub])]
  exact ih fun w => k w - if (w : V) = u then 1 else 0

/-- The trees on `V` in which every vertex `v` has degree `k v + 1` are as many as the sequences of
`n` vertices in which every vertex `v` occurs `k v` times, where `n + 2` is the number of
vertices. -/
private theorem card_isTree_eq_card_count (n : ℕ) :
    ∀ (V : Type*) [Fintype V], Fintype.card V = n + 2 → ∀ k : V → ℕ,
      Nat.card {T : SimpleGraph V // T.IsTree ∧ ∀ v, (T.neighborSet v).ncard = k v + 1} =
        Nat.card {f : Fin n → V // ∀ v, {i | f i = v}.ncard = k v} := by
  induction n with
  | zero => exact fun V _ hV k => card_isTree_eq_card_count_of_card_eq_two hV k
  | succ n ih =>
    intro V _ hV k
    classical
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
    by_cases hleaf : ∃ ℓ, k ℓ = 0
    · -- Sort the trees by the neighbour of the leaf `ℓ`, and the sequences by their first entry.
      obtain ⟨ℓ, hℓ⟩ := hleaf
      rw [card_isTree_eq_sum k hℓ, card_count_succ]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hu : u = ℓ
      · subst hu
        have : IsEmpty {T : SimpleGraph V //
            (T.IsTree ∧ ∀ v, (T.neighborSet v).ncard = k v + 1) ∧ T.Adj u u} :=
          ⟨fun T => T.val.irrefl T.property.2⟩
        have : IsEmpty {g : Fin n → V //
            ∀ v, {i | g i = v}.ncard + (if v = u then 1 else 0) = k v} :=
          ⟨fun g => by simpa [hℓ] using g.property u⟩
        rw [Nat.card_of_isEmpty, Nat.card_of_isEmpty]
      have hs : Fintype.card ({ℓ}ᶜ : Set V) = n + 2 := by
        have := Set.ncard_add_ncard_compl {ℓ}
        rw [Set.ncard_singleton, Nat.card_eq_fintype_card, hV, ← Nat.card_coe_set_eq,
          Nat.card_eq_fintype_card] at this
        omega
      exact card_isTree_adj_eq_card_count hu hs k hℓ (ih _ hs)
    · push Not at hleaf
      rw [card_isTree_eq_zero hleaf, card_count_eq_zero (by omega) hleaf]

/-! ### The Prüfer correspondence and Cayley's formula -/

/-- **The Prüfer correspondence.** On a finite type with `n ≥ 2` elements, the trees correspond
bijectively to the sequences of `n - 2` vertices, in such a way that every vertex occurs in the
sequence of a tree one time fewer than its degree in the tree. -/
theorem exists_equiv_isTree_pruferCode [Fintype V] (hV : 2 ≤ Fintype.card V) :
    ∃ φ : {T : SimpleGraph V // T.IsTree} ≃ (Fin (Fintype.card V - 2) → V),
      ∀ (T : {T : SimpleGraph V // T.IsTree}) (v : V),
        {i | φ T i = v}.ncard + 1 = (T.val.neighborSet v).ncard := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  -- Sort trees by their degrees minus one, and sequences by their numbers of occurrences.
  let D : {T : SimpleGraph V // T.IsTree} → V → ℕ := fun T v => (T.val.neighborSet v).ncard - 1
  let C : (Fin (Fintype.card V - 2) → V) → V → ℕ := fun f v => {i | f i = v}.ncard
  have hpos (T : SimpleGraph V) (hT : T.IsTree) (v : V) : 0 < (T.neighborSet v).ncard := by
    rw [ncard_neighborSet]
    exact hT.connected.preconnected.degree_pos_of_nontrivial v
  have hfiber (k : V → ℕ) : Nat.card {T // D T = k} = Nat.card {f // C f = k} := by
    rw [Nat.card_congr ((Equiv.subtypeSubtypeEquivSubtypeInter (fun T : SimpleGraph V => T.IsTree)
      (fun T => (fun v => (T.neighborSet v).ncard - 1) = k)).trans
        (Equiv.subtypeEquivRight fun T => ?_)),
      card_isTree_eq_card_count (Fintype.card V - 2) V (by omega) k]
    · exact Nat.card_congr (Equiv.subtypeEquivRight fun f => funext_iff.symm)
    · simp only [funext_iff]
      refine and_congr_right fun hT => forall_congr' fun v => ?_
      have := hpos T hT v
      omega
  have e (k : V → ℕ) : {T // D T = k} ≃ {f // C f = k} :=
    Classical.choice (Finite.card_eq.1 (hfiber k))
  refine ⟨(Equiv.sigmaFiberEquiv D).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv C)), fun T v => ?_⟩
  have hC : {i | (e (D T) ⟨T, rfl⟩).val i = v}.ncard = (T.val.neighborSet v).ncard - 1 :=
    congr_fun (e (D T) ⟨T, rfl⟩).property v
  have := hpos T.val T.property v
  rw [Equiv.trans_apply, Equiv.trans_apply,
    show (Equiv.sigmaFiberEquiv D).symm T = ⟨D T, ⟨T, rfl⟩⟩ from rfl,
    Equiv.sigmaCongrRight_apply, Equiv.sigmaFiberEquiv_apply]
  dsimp only
  omega

/-- **Cayley's formula.** A nonempty finite type with `n` elements carries `n ^ (n - 2)` trees. -/
theorem card_isTree [Finite V] [Nonempty V] :
    Nat.card {T : SimpleGraph V // T.IsTree} = Nat.card V ^ (Nat.card V - 2) := by
  have := Fintype.ofFinite V
  rcases subsingleton_or_nontrivial V with hV | hV
  · have : Unique {T : SimpleGraph V // T.IsTree} :=
      { default := ⟨⊥, .of_subsingleton⟩
        uniq := fun T => Subtype.ext (Subsingleton.elim _ _) }
    rw [Nat.card_unique, Nat.card_unique]
    rfl
  · obtain ⟨φ, -⟩ := exists_equiv_isTree_pruferCode (V := V)
      (Fintype.one_lt_card_iff_nontrivial.2 hV)
    rw [Nat.card_congr φ, Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_fin]

end SimpleGraph
