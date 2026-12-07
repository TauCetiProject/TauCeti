/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import TauCeti.Combinatorics.SimpleGraph.Transitive

import Mathlib.Data.Set.PowersetCard
import Mathlib.Logic.Equiv.Fintype
import TauCeti.Combinatorics.SimpleGraph.Degree

/-!
# Kneser graphs

For a family `𝓕` of finite subsets of `α`, the Kneser graph `TauCeti.kneserGraphOf 𝓕` has the
members of `𝓕` as vertices, two of them adjacent when they are distinct and disjoint. The Kneser
graph `TauCeti.kneserGraph α k`, written `KG(α, k)`, is the case of the `k`-element subsets
of `α`; the theorem `TauCeti.kneserGraph_eq_kneserGraphOf` turns results stated for
`kneserGraphOf` into results for `kneserGraph`. The clause "distinct" matters only for the empty
set, which is disjoint from itself: with it, `∅` is adjacent to every other member of the family
and the graph has no loop.

Kneser graphs are the subject of Lovász's theorem on their chromatic number and of Dol'nikov's
bound by the colourability defect. This file sets up the graphs and their basic facts. A bijection
of ground types induces an isomorphism of Kneser graphs; through it the permutations of `α` act on
`KG(α, k)`, transitively on its vertices and on its darts, so Kneser graphs (the Petersen graph
among them) are vertex- and arc-transitive.

## Main definitions

* `TauCeti.kneserGraphOf 𝓕`: the Kneser graph of a family `𝓕 : Set (Finset α)`.
* `TauCeti.kneserGraph α k`: the Kneser graph of the `k`-element subsets of `α`.
* `TauCeti.petersenGraph`: the Petersen graph `KG(5, 2)`.
* `TauCeti.kneserGraphOneIso α`: `KG(α, 1)` is isomorphic to the complete graph on `α`.
* `Function.Embedding.kneserGraphOfEmbedding`: an injection `f : α ↪ β` that sends each member
  of `𝓕` into `𝓖` induces an embedding of `kneserGraphOf 𝓕` into `kneserGraphOf 𝓖`.
* `Function.Embedding.kneserGraphEmbedding`: an injection `f : α ↪ β` induces an embedding of
  `KG(α, k)` into `KG(β, k)`.
* `Equiv.finsetCardCongr`: a bijection `e : α ≃ β` induces a bijection of the `k`-element subsets
  of `α` with those of `β`, the vertex map of the isomorphisms below.
* `Equiv.kneserGraphIso`: a bijection `e : α ≃ β` induces an isomorphism of `KG(α, k)` with
  `KG(β, k)`; it sends the identity and composites of bijections to the identity and composites
  of isomorphisms (`Equiv.kneserGraphIso_refl`, `Equiv.kneserGraphIso_trans`).

## Main results

* `TauCeti.kneserGraph_eq_bot_iff`: for finite `α`, `KG(α, k)` has no edge exactly when `k = 0`
  or `|α| < 2k`.
* `TauCeti.kneserGraph_degree`, `TauCeti.isRegularOfDegree_kneserGraph`: for finite `α` and
  `k ≥ 1`, every vertex of `KG(α, k)` has degree `binom(|α| - k, k)`.
* `TauCeti.petersenGraph_card`: the Petersen graph has `10` vertices, is `3`-regular and has `15`
  edges.
* `TauCeti.isVertexTransitive_kneserGraph`, `TauCeti.isArcTransitive_kneserGraph`: for every
  ground type `α` and every `k`, `KG(α, k)` is vertex- and arc-transitive, already under the
  permutations of `α` (`TauCeti.exists_kneserGraphIso_apply_eq`,
  `TauCeti.exists_kneserGraphIso_apply_eq_and_apply_eq`).

## References

* L. Lovász, *Kneser's conjecture, chromatic number, and homotopy*, J. Combin. Theory Ser. A 25
  (1978), 319-324.
* J. Matoušek, *Using the Borsuk-Ulam theorem*, Springer, 2003, Section 3.3.
* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Universitext, Springer, 2012,
  Section 1.4.5, p. 10 (the Petersen graph).
* C. Godsil and G. Royle, *Algebraic Graph Theory*, Graduate Texts in Mathematics 207, Springer,
  2001, §3.1 (vertex-transitive graphs) and §4.1 (arc-transitive graphs).

The count of the edges of the Petersen graph by the handshake lemma follows B. Braams,
`lean-ASGT` (<https://github.com/bjbraams/lean-ASGT>), file `ASGT/GraphSpectra/Families.lean`
(`petersenGraph_card`), adapted with AI assistance.
-/

public section

open Finset SimpleGraph

namespace TauCeti

variable {α : Type*}

/-- The Kneser graph of a family `𝓕` of finite sets: its vertices are the members of `𝓕`, two of
them adjacent when they are distinct and disjoint. -/
def kneserGraphOf (𝓕 : Set (Finset α)) : SimpleGraph 𝓕 :=
  fromRel fun A B => Disjoint (A : Finset α) B

/-- The Kneser graph `KG(α, k)`: the `k`-element subsets of `α`, two adjacent when they are
distinct and disjoint. -/
def kneserGraph (α : Type*) (k : ℕ) : SimpleGraph {s : Finset α | s.card = k} :=
  kneserGraphOf {s : Finset α | s.card = k}

section Of

variable {𝓕 : Set (Finset α)}

/-- Two members of `𝓕` are adjacent in `kneserGraphOf 𝓕` when they are distinct and disjoint. -/
@[simp, grind =]
theorem kneserGraphOf_adj {A B : 𝓕} :
    (kneserGraphOf 𝓕).Adj A B ↔ A ≠ B ∧ Disjoint (A : Finset α) B := by
  rw [kneserGraphOf, fromRel_adj]
  exact and_congr_right' (or_iff_left_of_imp fun h => h.symm)

/-- A nonempty member of `𝓕` is adjacent to exactly the members disjoint from it. -/
theorem kneserGraphOf_adj_iff_disjoint {A B : 𝓕} (hA : (A : Finset α).Nonempty) :
    (kneserGraphOf 𝓕).Adj A B ↔ Disjoint (A : Finset α) B := by
  rw [kneserGraphOf_adj, and_iff_right_of_imp]
  rintro h rfl
  exact hA.ne_empty ((disjoint_self_iff_empty _).1 h)

/-- Adjacency in `kneserGraphOf 𝓕` is decidable when equality on `α` is. -/
instance [DecidableEq α] (𝓕 : Set (Finset α)) : DecidableRel (kneserGraphOf 𝓕).Adj :=
  fun _ _ => decidable_of_iff' _ kneserGraphOf_adj

end Of

section KneserGraph

variable {k : ℕ}

/-- `KG(α, k)` is `kneserGraphOf` of the family of the `k`-element subsets of `α`. -/
theorem kneserGraph_eq_kneserGraphOf (α : Type*) (k : ℕ) :
    kneserGraph α k = kneserGraphOf {s : Finset α | s.card = k} :=
  (rfl)

/-- Two `k`-subsets are adjacent in `KG(α, k)` when they are distinct and disjoint. -/
@[simp, grind =]
theorem kneserGraph_adj {A B : {s : Finset α | s.card = k}} :
    (kneserGraph α k).Adj A B ↔ A ≠ B ∧ Disjoint (A : Finset α) B := by
  rw [kneserGraph_eq_kneserGraphOf, kneserGraphOf_adj]

/-- For `k ≥ 1`, two `k`-subsets are adjacent in `KG(α, k)` exactly when they are disjoint. -/
theorem kneserGraph_adj_iff_disjoint (hk : 0 < k) {A B : {s : Finset α | s.card = k}} :
    (kneserGraph α k).Adj A B ↔ Disjoint (A : Finset α) B := by
  rw [kneserGraph_eq_kneserGraphOf]
  exact kneserGraphOf_adj_iff_disjoint (card_pos.1 (A.property.symm ▸ hk))

/-- Adjacency in `KG(α, k)` is decidable when equality on `α` is. -/
instance [DecidableEq α] (k : ℕ) : DecidableRel (kneserGraph α k).Adj :=
  fun A B => decidable_of_iff ((kneserGraphOf {s : Finset α | s.card = k}).Adj A B)
    (by rw [kneserGraph_eq_kneserGraphOf])

/-- The vertex type `{s : Finset α | s.card = 0}` of `KG(α, 0)` has the single member `∅`. -/
instance instUniqueCardEqZero : Unique {s : Finset α | s.card = 0} where
  default := ⟨∅, card_empty⟩
  uniq s := Subtype.ext (card_eq_zero.mp s.property)

/-- `KG(α, 0)` has no edge: its one vertex is `∅`, and the clause `A ≠ B` removes the loop. -/
@[simp]
theorem kneserGraph_zero (α : Type*) : kneserGraph α 0 = ⊥ :=
  (SimpleGraph.subsingleton_iff.2 inferInstance).elim _ _

/-- For finite `α`, `KG(α, k)` has no edge exactly when `k = 0` or `|α| < 2k`. -/
theorem kneserGraph_eq_bot_iff [Fintype α] :
    kneserGraph α k = ⊥ ↔ k = 0 ∨ Fintype.card α < 2 * k := by
  classical
  refine ⟨fun h => ?_, ?_⟩
  · refine or_iff_not_imp_left.2 fun hk => not_le.1 fun hle => ?_
    obtain ⟨A, -, hA⟩ := exists_subset_card_eq (s := (univ : Finset α)) (n := k)
      (by rw [card_univ]; omega)
    obtain ⟨B, hBA, hB⟩ := exists_subset_card_eq (s := Aᶜ) (n := k)
      (by rw [card_compl, hA]; omega)
    have hadj : (kneserGraph α k).Adj ⟨A, hA⟩ ⟨B, hB⟩ :=
      (kneserGraph_adj_iff_disjoint (Nat.pos_of_ne_zero hk)).2
        (subset_compl_iff_disjoint_left.1 hBA)
    simp only [h, bot_adj] at hadj
  · rintro (rfl | hlt)
    · exact kneserGraph_zero α
    · ext A B
      simp only [kneserGraph_adj, bot_adj, iff_false, not_and]
      intro _ hAB
      refine not_disjoint_iff_nonempty_inter.2
        (inter_nonempty_of_card_lt_card_add_card (subset_univ _) (subset_univ _) ?_) hAB
      rwa [card_univ, A.property, B.property, ← two_mul]

/-- For finite `α` with `|α| < 2k`, `KG(α, k)` has no edge: two disjoint `k`-subsets need `2k`
points. -/
theorem kneserGraph_eq_bot [Fintype α] (h : Fintype.card α < 2 * k) : kneserGraph α k = ⊥ :=
  kneserGraph_eq_bot_iff.2 (Or.inr h)

/-- For finite `α` and `k ≥ 1`, every vertex of `KG(α, k)` has degree `binom(|α| - k, k)`: its
neighbours are the `k`-subsets of its complement. -/
theorem kneserGraph_degree [Fintype α] (hk : 0 < k) (A : {s : Finset α | s.card = k})
    [Fintype ((kneserGraph α k).neighborSet A)] :
    (kneserGraph α k).degree A = (Fintype.card α - k).choose k := by
  classical
  have hA : #(A : Finset α)ᶜ = Fintype.card α - k := by rw [card_compl, A.property]
  rw [← card_neighborFinset_eq_degree, ← hA, ← card_powersetCard]
  refine card_nbij Subtype.val (fun B hB => ?_) Subtype.val_injective.injOn fun s hs => ?_
  · rw [mem_coe, mem_neighborFinset, kneserGraph_adj_iff_disjoint hk] at hB
    exact mem_powersetCard.2 ⟨subset_compl_iff_disjoint_left.2 hB, B.property⟩
  · obtain ⟨hsA, hs⟩ := mem_powersetCard.1 hs
    refine ⟨⟨s, hs⟩, ?_, rfl⟩
    rw [mem_coe, mem_neighborFinset, kneserGraph_adj_iff_disjoint hk]
    exact subset_compl_iff_disjoint_left.1 hsA

/-- For finite `α` and `k ≥ 1`, `KG(α, k)` is regular of degree `binom(|α| - k, k)`. -/
theorem isRegularOfDegree_kneserGraph [Fintype α] (hk : 0 < k)
    [(kneserGraph α k).LocallyFinite] :
    (kneserGraph α k).IsRegularOfDegree ((Fintype.card α - k).choose k) :=
  fun A => kneserGraph_degree hk A

/-- `KG(α, 1)` is isomorphic to the complete graph on `α`, by `{a} ↦ a`. -/
noncomputable def kneserGraphOneIso (α : Type*) : kneserGraph α 1 ≃g completeGraph α :=
  RelIso.symm
    -- `Set.powersetCard α 1` is by definition the vertex type `{s : Finset α | s.card = 1}`,
    -- and `Set.powersetCard.ofSingleton a` is by definition the vertex `{a}`.
    { toEquiv := Set.powersetCard.ofSingleton
      map_rel_iff' {a b} := by
        rw [kneserGraph_adj, completeGraph_eq_top, top_adj]
        exact ⟨fun h hab => h.1 (congrArg _ hab), fun h =>
          ⟨fun h' => h (Set.powersetCard.ofSingleton.injective h'), disjoint_singleton.2 h⟩⟩ }

/-- The inverse of `kneserGraphOneIso α` sends `a` to `{a}`. -/
@[simp]
theorem val_kneserGraphOneIso_symm_apply (a : α) :
    ((kneserGraphOneIso α).symm a : Finset α) = {a} :=
  (rfl)

/-- The isomorphism `kneserGraphOneIso α` sends `{a}` to `a`. -/
@[simp]
theorem kneserGraphOneIso_apply_singleton (a : α) :
    kneserGraphOneIso α ⟨{a}, card_singleton a⟩ = a :=
  ((kneserGraphOneIso α).eq_symm_apply).1
    (Subtype.ext (val_kneserGraphOneIso_symm_apply a).symm)

/-- The isomorphism `kneserGraphOneIso α` sends a vertex `A` to the element `a` with
`A = {a}`. -/
@[simp]
theorem singleton_kneserGraphOneIso_apply (A : {s : Finset α | s.card = 1}) :
    ({kneserGraphOneIso α A} : Finset α) = A := by
  simpa only [val_kneserGraphOneIso_symm_apply] using
    congrArg Subtype.val ((kneserGraphOneIso α).symm_apply_apply A)

end KneserGraph

/-- The Petersen graph `KG(5, 2)`: the `2`-element subsets of `Fin 5`, two of them adjacent when
they are disjoint. -/
abbrev petersenGraph : SimpleGraph {s : Finset (Fin 5) | s.card = 2} :=
  kneserGraph (Fin 5) 2

/-- The Petersen graph has `10` vertices, is `3`-regular and has `15` edges. -/
theorem petersenGraph_card :
    Fintype.card {s : Finset (Fin 5) | s.card = 2} = 10 ∧ petersenGraph.IsRegularOfDegree 3 ∧
      petersenGraph.edgeFinset.card = 15 := by
  have hcard : Fintype.card {s : Finset (Fin 5) | s.card = 2} = 10 := by decide
  have hreg : petersenGraph.IsRegularOfDegree 3 := by
    simpa using isRegularOfDegree_kneserGraph (α := Fin 5) two_pos
  refine ⟨hcard, hreg, ?_⟩
  have h := hreg.two_mul_card_edgeFinset
  rw [hcard] at h
  omega

end TauCeti

namespace Function.Embedding

open TauCeti

variable {α β : Type*}

/-- An injection `f : α ↪ β` that maps every member of `𝓕` into `𝓖` induces an embedding of
`kneserGraphOf 𝓕` into `kneserGraphOf 𝓖`, given by `A ↦ A.map f`. -/
def kneserGraphOfEmbedding (f : α ↪ β) {𝓕 : Set (Finset α)} {𝓖 : Set (Finset β)}
    (h : ∀ A ∈ 𝓕, A.map f ∈ 𝓖) : kneserGraphOf 𝓕 ↪g kneserGraphOf 𝓖 where
  toEmbedding := (mapEmbedding f).toEmbedding.subtypeMap fun A hA => h A hA
  map_rel_iff' {A B} := by
    rw [kneserGraphOf_adj, kneserGraphOf_adj, ne_eq, ne_eq, EmbeddingLike.apply_eq_iff_eq]
    -- The vertex `subtypeMap _ _ A` has the value `mapEmbedding f A = A.map f` by definition.
    exact and_congr_right' (disjoint_map f)

/-- The embedding `f.kneserGraphOfEmbedding h` sends `A` to `A.map f`. -/
@[simp]
theorem val_kneserGraphOfEmbedding_apply (f : α ↪ β) {𝓕 : Set (Finset α)}
    {𝓖 : Set (Finset β)} (h : ∀ A ∈ 𝓕, A.map f ∈ 𝓖) (A : 𝓕) :
    (f.kneserGraphOfEmbedding h A : Finset β) = (A : Finset α).map f :=
  (rfl)

/-- An injection `f : α ↪ β` induces an embedding of `KG(α, k)` into `KG(β, k)`, given by
`A ↦ A.map f`. -/
def kneserGraphEmbedding (f : α ↪ β) (k : ℕ) : kneserGraph α k ↪g kneserGraph β k where
  toEmbedding := (f.kneserGraphOfEmbedding fun _ hA => (card_map f).trans hA).toEmbedding
  map_rel_iff' {A B} := by
    rw [kneserGraph_eq_kneserGraphOf, kneserGraph_eq_kneserGraphOf]
    exact (f.kneserGraphOfEmbedding fun _ hA => (card_map f).trans hA).map_rel_iff

/-- The embedding `f.kneserGraphEmbedding k` sends `A` to `A.map f`. -/
@[simp]
theorem val_kneserGraphEmbedding_apply (f : α ↪ β) (k : ℕ) (A : {s : Finset α | s.card = k}) :
    (f.kneserGraphEmbedding k A : Finset β) = (A : Finset α).map f :=
  (rfl)

end Function.Embedding

namespace Equiv

open TauCeti

variable {α β γ : Type*}

/-- A bijection `e : α ≃ β` induces a bijection of the `k`-element subsets of `α` with those of
`β`, given by `s ↦ s.map e`. -/
def finsetCardCongr (e : α ≃ β) (k : ℕ) :
    {s : Finset α | s.card = k} ≃ {s : Finset β | s.card = k} :=
  e.finsetCongr.subtypeEquiv fun s => by simp

/-- The bijection `e.finsetCardCongr k` sends `s` to `s.map e`. -/
@[simp]
theorem val_finsetCardCongr_apply (e : α ≃ β) (k : ℕ) (s : {s : Finset α | s.card = k}) :
    (e.finsetCardCongr k s : Finset β) = (s : Finset α).map e.toEmbedding :=
  (rfl)

/-- The identity of `α` induces the identity of its `k`-element subsets. -/
@[simp]
theorem finsetCardCongr_refl (k : ℕ) : (Equiv.refl α).finsetCardCongr k = Equiv.refl _ := by
  ext s : 2
  simp

/-- The bijection induced by a composite of bijections is the composite of the induced
bijections. -/
@[simp]
theorem finsetCardCongr_trans (e : α ≃ β) (f : β ≃ γ) (k : ℕ) :
    (e.trans f).finsetCardCongr k = (e.finsetCardCongr k).trans (f.finsetCardCongr k) := by
  ext s : 2
  simp [Finset.map_map]

/-- The inverse of the bijection induced by `e` is induced by `e.symm`. -/
@[simp]
theorem finsetCardCongr_symm (e : α ≃ β) (k : ℕ) :
    (e.finsetCardCongr k).symm = e.symm.finsetCardCongr k :=
  (rfl)

/-- A bijection `e : α ≃ β` induces an isomorphism of `KG(α, k)` with `KG(β, k)`, given by
`A ↦ A.map e`. -/
def kneserGraphIso (e : α ≃ β) (k : ℕ) : kneserGraph α k ≃g kneserGraph β k where
  toEquiv := e.finsetCardCongr k
  map_rel_iff' {A B} := by simp [Subtype.ext_iff, disjoint_map]

/-- On vertices, `e.kneserGraphIso k` is the bijection `e.finsetCardCongr k`, sending `A` to
`A.map e`. -/
@[simp]
theorem kneserGraphIso_apply (e : α ≃ β) (k : ℕ) (A : {s : Finset α | s.card = k}) :
    e.kneserGraphIso k A = e.finsetCardCongr k A :=
  (rfl)

/-- As a map of vertices, `e.kneserGraphIso k` is the embedding induced by `e`. -/
@[simp]
theorem toEmbedding_kneserGraphIso (e : α ≃ β) (k : ℕ) :
    (e.kneserGraphIso k).toEmbedding = e.toEmbedding.kneserGraphEmbedding k := by
  ext A : 2
  simp

/-- The identity of `α` induces the identity of `KG(α, k)`. -/
@[simp]
theorem kneserGraphIso_refl (k : ℕ) : (Equiv.refl α).kneserGraphIso k = Iso.refl := by
  ext A : 1
  simp

/-- The isomorphism induced by a composite of bijections is the composite of the induced
isomorphisms. -/
@[simp]
theorem kneserGraphIso_trans (e : α ≃ β) (f : β ≃ γ) (k : ℕ) :
    (e.trans f).kneserGraphIso k = (e.kneserGraphIso k).trans (f.kneserGraphIso k) := by
  ext A : 1
  simp

/-- The inverse of the isomorphism induced by `e` is induced by `e.symm`. -/
@[simp]
theorem kneserGraphIso_symm (e : α ≃ β) (k : ℕ) :
    (e.kneserGraphIso k).symm = e.symm.kneserGraphIso k :=
  (rfl)

end Equiv

namespace TauCeti

variable {α : Type*} {k : ℕ}

/-- Any `k`-subset of `α` is carried to any other by the bijection induced by a permutation of
`α`. -/
theorem exists_finsetCardCongr_apply_eq (A B : {s : Finset α | s.card = k}) :
    ∃ σ : Equiv.Perm α, σ.finsetCardCongr k A = B :=
  let ⟨σ, hσ⟩ := Equiv.Perm.exists_map_finset_eq (A : Finset α) B (A.property.trans B.property.symm)
  ⟨σ, Subtype.ext hσ⟩

/-- Any `k`-subset of `α` is carried to any other by the automorphism of `KG(α, k)` induced by a
permutation of `α`. -/
theorem exists_kneserGraphIso_apply_eq (A B : {s : Finset α | s.card = k}) :
    ∃ σ : Equiv.Perm α, σ.kneserGraphIso k A = B :=
  exists_finsetCardCongr_apply_eq A B

/-- Any pair of disjoint `k`-subsets of `α` is carried to any other such pair by the automorphism
of `KG(α, k)` induced by a permutation of `α`. -/
theorem exists_kneserGraphIso_apply_eq_and_apply_eq {A B A' B' : {s : Finset α | s.card = k}}
    (hAB : Disjoint (A : Finset α) B) (hAB' : Disjoint (A' : Finset α) B') :
    ∃ σ : Equiv.Perm α, σ.kneserGraphIso k A = A' ∧ σ.kneserGraphIso k B = B' := by
  -- Match `A` with `A'` and `B` with `B'`, then extend the matching to a permutation of `α`.
  let e := ((A : Finset α).equivOfCardEq (A.property.trans A'.property.symm)).sumCongr
    ((B : Finset α).equivOfCardEq (B.property.trans B'.property.symm))
  have hinj {s t : Finset α} (h : Disjoint s t) :
      Function.Injective (Sum.elim (Subtype.val : s → α) (Subtype.val : t → α)) :=
    Subtype.val_injective.sumElim Subtype.val_injective fun a b hab =>
      Finset.disjoint_left.1 h a.property (hab ▸ b.property)
  obtain ⟨σ, hσ⟩ :=
    Equiv.Perm.exists_extending_pair _ _ (hinj hAB) ((hinj hAB').comp e.injective)
  -- A permutation mapping a finite set into one of the same size maps it onto it.
  have hmap {s t : Finset α} (hst : s.card = t.card) (hmem : ∀ x ∈ s, σ x ∈ t) :
      s.map σ.toEmbedding = t :=
    eq_of_subset_of_card_le (fun y hy => by
      obtain ⟨x, hx, rfl⟩ := mem_map.1 hy
      exact hmem x hx) (by simp [hst])
  refine ⟨σ, Subtype.ext (hmap (A.property.trans A'.property.symm) fun x hx => ?_),
    Subtype.ext (hmap (B.property.trans B'.property.symm) fun x hx => ?_)⟩
  · simpa [e] using congrArg (· ∈ (A' : Finset α)) (hσ (.inl ⟨x, hx⟩))
  · simpa [e] using congrArg (· ∈ (B' : Finset α)) (hσ (.inr ⟨x, hx⟩))

variable (α k) in
/-- **Kneser graphs are vertex-transitive.** For every ground type `α` and every `k`, the
automorphism group of `KG(α, k)` acts transitively on its vertices. -/
theorem isVertexTransitive_kneserGraph : (kneserGraph α k).IsVertexTransitive :=
  isVertexTransitive_iff.2 fun A B =>
    let ⟨σ, hσ⟩ := exists_kneserGraphIso_apply_eq A B
    ⟨σ.kneserGraphIso k, hσ⟩

variable (α k) in
/-- **Kneser graphs are arc-transitive.** For every ground type `α` and every `k`, the
automorphism group of `KG(α, k)` acts transitively on its darts. -/
theorem isArcTransitive_kneserGraph : (kneserGraph α k).IsArcTransitive :=
  isArcTransitive_iff.2 fun _ _ _ _ h h' =>
    let ⟨σ, hσ⟩ :=
      exists_kneserGraphIso_apply_eq_and_apply_eq (kneserGraph_adj.1 h).2 (kneserGraph_adj.1 h').2
    ⟨σ.kneserGraphIso k, hσ⟩

end TauCeti
