/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.SetTheory.Cardinal.NatCard
import TauCeti.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Combinatorics.SimpleGraph.Finite
import TauCeti.Data.Fintype.Fiber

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
* `SimpleGraph.card_isTree_degree_eq_card_fun`: for `k : V → ℕ`, the trees in which every vertex
  `v` has degree `k v + 1` are as many as the sequences of length `n - 2` in which every vertex
  `v` occurs `k v` times.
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

/-! ### The two recursions -/

section Count

variable [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- The number of indices at which `f` takes the value `v` is the occurrence count of `v`. -/
private theorem ncard_setOf_eq_occCount {X : Type*} (f : X → V) (v : V) :
    {i | f i = v}.ncard = Function.occCount f v := by
  rw [Function.occCount_def, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun _ => Set.mem_ofPred)

omit [DecidableEq V] in
/-- If every vertex occurs in a sequence, the sequence has at least as many entries as there are
vertices. -/
private theorem card_count_eq_zero {m : ℕ} (hm : m < Fintype.card V) {k : V → ℕ}
    (hk : ∀ v, k v ≠ 0) : Nat.card {f : Fin m → V // ∀ v, {i | f i = v}.ncard = k v} = 0 := by
  have : IsEmpty {f : Fin m → V // ∀ v, {i | f i = v}.ncard = k v} := by
    refine ⟨fun f => ?_⟩
    have hsum := Function.sum_occCount_eq_card f.val (T := Finset.univ) fun _ => Finset.mem_univ _
    simp only [← ncard_setOf_eq_occCount, f.property, Nat.card_eq_fintype_card,
      Fintype.card_fin] at hsum
    have : ∑ _v : V, 1 ≤ ∑ v, k v :=
      Finset.sum_le_sum fun v _ => Nat.one_le_iff_ne_zero.2 (hk v)
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at this
    omega
  exact Nat.card_of_isEmpty

/-- Sorting the sequences of length `m + 1` by their first entry. -/
private theorem card_count_succ (m : ℕ) (k : V → ℕ) :
    Nat.card {f : Fin (m + 1) → V // ∀ v, {i | f i = v}.ncard = k v} =
      ∑ u, Nat.card {g : Fin m → V //
        ∀ v, {i | g i = v}.ncard + (if v = u then 1 else 0) = k v} := by
  rw [← Nat.card_sigma]
  refine Nat.card_congr (((Fin.consEquiv fun _ => V).symm.subtypeEquiv fun f => ?_).trans
    (Equiv.subtypeProdEquivSigmaSubtype fun (u : V) (g : Fin m → V) =>
      ∀ v, {i | g i = v}.ncard + (if v = u then 1 else 0) = k v))
  -- Splitting off the first entry `f 0` leaves the occurrences in the tail `f ∘ Fin.succ`.
  simp only [Fin.consEquiv_symm_apply, ncard_setOf_eq_occCount, ← Function.occCount_succ f,
    Fin.tail_def, Function.comp_def, @eq_comm _ (f 0)]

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
      (Set.mem_ofPred.2 h))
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
      exact Set.eq_empty_of_forall_notMem fun i h =>
        Set.mem_compl_singleton_iff.1 (g.val i).property (Set.mem_ofPred.1 h)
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
        exact (T.mem_neighborSet ℓ u).2 hadj
      exact ⟨⟨hT, hau ▸ ha⟩, fun w => hdeg w⟩
    · rintro ⟨⟨hT, hℓ⟩, hdeg⟩
      refine ⟨⟨hT, fun v => ?_⟩, (T.mem_neighborSet ℓ u).1 (hℓ ▸ Set.mem_singleton u)⟩
      by_cases hv : v = ℓ
      · subst hv
        rw [hℓ, Set.ncard_singleton, hk]
      · exact hdeg ⟨v, hv⟩
  refine Nat.card_congr ((Equiv.subtypeEquivRight hiff).trans <|
    (Equiv.subtypeSubtypeEquivSubtypeInter _ _).symm.trans <|
      ((isTreeLeafEquiv hu).subtypeEquiv fun T => forall_congr' fun w => ?_).trans <|
        Equiv.subtypeSubtypeEquivSubtypeInter _ _)
  -- Deleting `ℓ` lowers the degree of its neighbour `u` by one and keeps the other degrees.
  classical
  have := Fintype.ofFinite V
  have hadj : T.val.Adj w ℓ ↔ (w : V) = u := by
    rw [adj_comm, ← mem_neighborSet, T.property.2, Set.mem_singleton_iff, eq_comm]
  rw [isTreeLeafEquiv_apply_coe, ncard_neighborSet, ncard_neighborSet,
    degree_induce_compl_singleton, if_congr hadj rfl rfl]
  split_ifs with h
  · have := (T.val.degree_pos_iff_exists_adj w).2 ⟨ℓ, hadj.2 h⟩
    omega
  · rfl

end Count

/-! ### Counting trees with prescribed degrees -/

/-- On a type with two elements, the complete graph is the only graph in which every vertex has
one neighbour, and it is a tree. -/
private theorem isTree_and_forall_ncard_neighborSet_eq_one_iff [Fintype V]
    (hV : Fintype.card V = 2) (T : SimpleGraph V) :
    (T.IsTree ∧ ∀ v, (T.neighborSet v).ncard = 1) ↔ T = ⊤ := by
  have hcompl (v : V) : ({v}ᶜ : Set V).ncard = 1 := by
    rw [Set.ncard_compl, Set.ncard_singleton, Nat.card_eq_fintype_card, hV]
  constructor
  · rintro ⟨-, hdeg⟩
    ext x y
    rw [top_adj]
    refine ⟨Adj.ne, fun hxy => ?_⟩
    obtain ⟨a, ha⟩ := Set.ncard_eq_one.1 (hdeg x)
    have hax : a ≠ x := ((T.mem_neighborSet x a).1 (ha ▸ Set.mem_singleton a)).ne'
    obtain ⟨b, hb⟩ := Set.ncard_eq_one.1 (hcompl x)
    have hya : y = a := by
      have hy : y ∈ ({x}ᶜ : Set V) := Set.mem_compl_singleton_iff.2 hxy.symm
      have ha' : a ∈ ({x}ᶜ : Set V) := Set.mem_compl_singleton_iff.2 hax
      rw [hb, Set.mem_singleton_iff] at hy ha'
      exact hy.trans ha'.symm
    rw [← mem_neighborSet, ha, hya]
    exact Set.mem_singleton a
  · rintro rfl
    have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
    refine ⟨⟨connected_top, IsAcyclic.of_card_le_two ?_⟩, fun v => ?_⟩
    · rw [ENat.card_eq_coe_fintype_card, hV]
      norm_num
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
        Set.ncard_le_ncard fun w h =>
          Set.mem_compl_singleton_iff.2 ((T.val.mem_neighborSet v w).1 h).ne'
      rw [Set.ncard_compl, Set.ncard_singleton, Nat.card_eq_fintype_card, hV] at hle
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

/-- **Trees with prescribed degrees.** On a finite type with `n + 2` elements, the trees in which
every vertex `v` has degree `k v + 1` are as many as the sequences of `n` vertices in which every
vertex `v` occurs `k v` times. -/
theorem card_isTree_degree_eq_card_fun [Fintype V] {n : ℕ} (hV : Fintype.card V = n + 2)
    (k : V → ℕ) :
    Nat.card {T : SimpleGraph V // T.IsTree ∧ ∀ v, (T.neighborSet v).ncard = k v + 1} =
      Nat.card {f : Fin n → V // ∀ v, {i | f i = v}.ncard = k v} := by
  induction n generalizing V with
  | zero => exact card_isTree_eq_card_count_of_card_eq_two hV k
  | succ n ih =>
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
        rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_compl, Set.ncard_singleton,
          Nat.card_eq_fintype_card, hV]
        omega
      exact card_isTree_adj_eq_card_count hu hs k hℓ (ih hs)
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
      card_isTree_degree_eq_card_fun (n := Fintype.card V - 2) (by omega) k]
    · exact Nat.card_congr (Equiv.subtypeEquivRight fun f => funext_iff.symm)
    · simp only [funext_iff]
      refine and_congr_right fun hT => forall_congr' fun v => ?_
      have := hpos T hT v
      omega
  have e (k : V → ℕ) : {T // D T = k} ≃ {f // C f = k} :=
    Classical.choice (Finite.card_eq.1 (hfiber k))
  refine ⟨(Equiv.sigmaFiberEquiv D).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv C)), fun T v => ?_⟩
  -- The fibre of `D` containing `T` is the fibre over `D T`, so `e` sends `T` into the fibre of
  -- `C` over `D T`.
  have hC : C (e _ ((Equiv.sigmaFiberEquiv D).symm T).2).val v = D T v :=
    (congr_fun (e _ _).property v).trans (congr_fun (Equiv.sigmaFiberEquiv_symm_apply_fst D T) v)
  have := hpos T.val T.property v
  rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.sigmaCongrRight_apply,
    Equiv.sigmaFiberEquiv_apply]
  dsimp only [C, D] at hC ⊢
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
