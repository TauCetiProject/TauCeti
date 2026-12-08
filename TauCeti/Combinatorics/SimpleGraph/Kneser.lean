/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.Action.End
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Data.Set.PowersetCard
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
bound by the colourability defect. This file sets up the graphs and their basic facts.

## Main definitions

* `TauCeti.kneserGraphOf 𝓕`: the Kneser graph of a family `𝓕 : Set (Finset α)`.
* `TauCeti.kneserGraph α k`: the Kneser graph of the `k`-element subsets of `α`.
* `TauCeti.petersenGraph`: the Petersen graph `KG(5, 2)`.
* `TauCeti.kneserGraphIsoOfEquiv k e`: the isomorphism `KG(α, k) ≃g KG(β, k)` induced by an
  equivalence `e : α ≃ β`.
* `TauCeti.kneserGraphOneIso α`: `KG(α, 1)` is isomorphic to the complete graph on `α`.
* `Function.Embedding.kneserGraphOfEmbedding`: an injection `f : α ↪ β` that sends each member
  of `𝓕` into `𝓖` induces an embedding of `kneserGraphOf 𝓕` into `kneserGraphOf 𝓖`.
* `Function.Embedding.kneserGraphEmbedding`: an injection `f : α ↪ β` induces an embedding of
  `KG(α, k)` into `KG(β, k)`.

## Main results

* `TauCeti.kneserGraphIsoOfEquiv_refl`, `TauCeti.kneserGraphIsoOfEquiv_symm`,
  `TauCeti.kneserGraphIsoOfEquiv_trans`: relabeling respects identities, inverses and composition.
* `TauCeti.kneserGraphIsoOfEquiv_one`, `TauCeti.kneserGraphIsoOfEquiv_mul`: on permutations,
  relabeling respects the identity and the product.
* `TauCeti.kneserGraphIsoOfEquiv_toEmbedding`: relabeling agrees with the embedding induced by
  the underlying injection.
* `TauCeti.kneserGraph_eq_bot_iff`: for finite `α`, `KG(α, k)` has no edge exactly when `k = 0`
  or `|α| < 2k`.
* `TauCeti.kneserGraph_degree`, `TauCeti.isRegularOfDegree_kneserGraph`: for finite `α` and
  `k ≥ 1`, every vertex of `KG(α, k)` has degree `binom(|α| - k, k)`.
* `TauCeti.petersenGraph_card`: the Petersen graph has `10` vertices, is `3`-regular and has `15`
  edges.

## References

* L. Lovász, *Kneser's conjecture, chromatic number, and homotopy*, J. Combin. Theory Ser. A 25
  (1978), 319-324.
* J. Matoušek, *Using the Borsuk-Ulam theorem*, Springer, 2003, Section 3.3.
* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Universitext, Springer, 2012,
  Section 1.4.5, p. 10 (the Petersen graph).
* C. Godsil, G. Royle, *Algebraic Graph Theory*, Graduate Texts in Mathematics 207, Springer,
  2001, Sections 1.6 and 3.1 (relabeling of Kneser graphs).

The relabeling isomorphism and its compatibility lemmas are adapted from B. Braams, `lean-ASGT`
(<https://github.com/bjbraams/lean-ASGT>), file
`ASGT/GraphSymmetryAndCayleyGraphs/Automorphisms.lean`.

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

namespace TauCeti

variable {α β γ : Type*}

/-- The isomorphism of Kneser graphs `KG(α, k) ≃g KG(β, k)` induced by an equivalence
`e : α ≃ β` of the ground types: it maps a `k`-subset of `α` to its image under `e`. -/
def kneserGraphIsoOfEquiv (k : ℕ) (e : α ≃ β) : kneserGraph α k ≃g kneserGraph β k where
  toEquiv := e.finsetCongr.subtypeEquiv fun s ↦ by
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, Equiv.finsetCongr_apply, Finset.card_map]
  -- Both constructions send a vertex A to A.map e.toEmbedding by definition.
  map_rel_iff' := (e.toEmbedding.kneserGraphEmbedding k).map_rel_iff

/-- The isomorphism `kneserGraphIsoOfEquiv k e` maps a `k`-subset to its image under `e`. -/
@[simp]
theorem val_kneserGraphIsoOfEquiv_apply (k : ℕ) (e : α ≃ β) (A : {s : Finset α | s.card = k}) :
    (kneserGraphIsoOfEquiv k e A : Finset β) = (A : Finset α).map e.toEmbedding :=
  (rfl)

/-- The embedding underlying the relabeling isomorphism is the Kneser graph embedding induced
by the underlying injection. -/
@[simp]
theorem kneserGraphIsoOfEquiv_toEmbedding (k : ℕ) (e : α ≃ β) :
    (kneserGraphIsoOfEquiv k e).toEmbedding = e.toEmbedding.kneserGraphEmbedding k :=
  (rfl)

/-- The identity of the ground type induces the identity of the Kneser graph. -/
@[simp]
theorem kneserGraphIsoOfEquiv_refl (α : Type*) (k : ℕ) :
    kneserGraphIsoOfEquiv k (Equiv.refl α) = Iso.refl :=
  RelIso.ext fun A ↦ Subtype.ext <| by
    rw [val_kneserGraphIsoOfEquiv_apply, Equiv.refl_toEmbedding, Finset.map_refl,
      RelIso.refl_apply]

/-- The inverse of an equivalence of ground types induces the inverse isomorphism of Kneser
graphs. -/
@[simp]
theorem kneserGraphIsoOfEquiv_symm (k : ℕ) (e : α ≃ β) :
    (kneserGraphIsoOfEquiv k e).symm = kneserGraphIsoOfEquiv k e.symm :=
  RelIso.ext fun A ↦ (kneserGraphIsoOfEquiv k e).injective <| Subtype.ext <| by
    rw [RelIso.apply_symm_apply, val_kneserGraphIsoOfEquiv_apply,
      val_kneserGraphIsoOfEquiv_apply, Finset.map_map,
      Function.Embedding.equiv_symm_toEmbedding_trans_toEmbedding, Finset.map_refl]

/-- A composition of equivalences of ground types induces the composition of the isomorphisms of
Kneser graphs. -/
theorem kneserGraphIsoOfEquiv_trans (k : ℕ) (e : α ≃ β) (e' : β ≃ γ) :
    kneserGraphIsoOfEquiv k (e.trans e') =
      (kneserGraphIsoOfEquiv k e).trans (kneserGraphIsoOfEquiv k e') :=
  RelIso.ext fun A ↦ Subtype.ext <| by
    rw [RelIso.trans_apply, val_kneserGraphIsoOfEquiv_apply, val_kneserGraphIsoOfEquiv_apply,
      val_kneserGraphIsoOfEquiv_apply, Finset.map_map, Equiv.trans_toEmbedding]

/-- The identity permutation of the ground type induces the identity automorphism of the Kneser
graph. -/
@[simp]
theorem kneserGraphIsoOfEquiv_one (α : Type*) (k : ℕ) :
    kneserGraphIsoOfEquiv k (1 : Equiv.Perm α) = 1 :=
  kneserGraphIsoOfEquiv_refl α k

/-- A product of permutations of the ground type induces the product of the automorphisms of the
Kneser graph. -/
@[simp]
theorem kneserGraphIsoOfEquiv_mul (k : ℕ) (σ τ : Equiv.Perm α) :
    kneserGraphIsoOfEquiv k (σ * τ) = kneserGraphIsoOfEquiv k σ * kneserGraphIsoOfEquiv k τ :=
  kneserGraphIsoOfEquiv_trans k τ σ

end TauCeti
