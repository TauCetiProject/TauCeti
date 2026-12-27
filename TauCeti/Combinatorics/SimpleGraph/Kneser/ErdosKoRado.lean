/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import TauCeti.Combinatorics.SimpleGraph.Kneser
import Mathlib.Combinatorics.SetFamily.KruskalKatona
import TauCeti.Data.Finset.Card

/-!
# The Erdős–Ko–Rado theorem for Kneser graphs

A set of vertices of the Kneser graph `KG(α, k)` is independent when no two of its members are
disjoint, so the cocliques of `KG(α, k)` with `k ≥ 1` are the intersecting families of
`k`-subsets of `α`. The star `TauCeti.kneserStar k a` of a point `a`, the `k`-subsets
containing `a`, is such a family, of size `binom(|α| - 1, k - 1)` when `k ≥ 1`. The
Erdős–Ko–Rado theorem says that no coclique is larger when `2k ≤ |α|`: this is
`TauCeti.indepNum_kneserGraph`, obtained by transporting Mathlib's `Finset.erdos_ko_rado` along
an enumeration `α ≃ Fin |α|`.

## Main results

* `TauCeti.isIndepSet_kneserStar`, `TauCeti.card_kneserStar`: stars are cocliques of size
  `binom(|α| - 1, k - 1)` for `k ≥ 1`.
* `TauCeti.indepNum_kneserGraph`: for `2k ≤ |α|`, the independence number of `KG(α, k)` is
  `binom(|α| - 1, k - 1)`.
* `TauCeti.indepNum_petersenGraph`: the Petersen graph `KG(5, 2)` has independence number `4`.
* `TauCeti.kneserStar_injective`: for `1 ≤ k < |α|`, distinct points have distinct stars.
* `TauCeti.card_inter_kneserStar_two_le_one`: two stars of `2`-subsets through different points
  share at most one vertex.
* `TauCeti.exists_subset_kneserStar_two`: a coclique of `KG(α, 2)` with at least four members
  lies in a star.
* `TauCeti.exists_eq_kneserStar_of_isIndepSet_kneserGraph_two`: for `|α| ≥ 5`, the cocliques of
  `KG(α, 2)` with `|α| - 1` members are the stars.

The proofs are adapted from `ASGT/CocliquesColouringsAndTheta/Kneser.lean` in the lean-ASGT
project (https://github.com/bjbraams/lean-ASGT).

## References

* C. Godsil and G. Royle, *Algebraic Graph Theory*, Graduate Texts in Mathematics 207, Springer,
  2001, Theorem 7.8.1, p. 146, and the remark on `v = 2r`, p. 147.
-/

public section

open Finset SimpleGraph

namespace TauCeti

variable {α : Type*} [Fintype α] {k : ℕ}

section Star

variable [DecidableEq α]

/-- The **star** of a point `a`: the vertices of `KG(α, k)` containing `a`. -/
def kneserStar (k : ℕ) (a : α) : Finset {s : Finset α | s.card = k} :=
  {s | a ∈ (s : Finset α)}

@[simp, grind =]
theorem mem_kneserStar {a : α} {s : {s : Finset α | s.card = k}} :
    s ∈ kneserStar k a ↔ a ∈ (s : Finset α) := by
  rw [kneserStar, mem_filter, and_iff_right (mem_univ s)]

/-- A star is a coclique of the Kneser graph: any two of its members share the point. -/
theorem isIndepSet_kneserStar (a : α) :
    (kneserGraph α k).IsIndepSet (kneserStar k a : Set {s : Finset α | s.card = k}) := by
  intro s hs t ht _ hadj
  rw [mem_coe, mem_kneserStar] at hs ht
  exact disjoint_left.mp (kneserGraph_adj.mp hadj).2 hs ht

/-- For `k ≥ 1`, the star of a point has `binom(|α| - 1, k - 1)` members: removing the point is
a bijection onto the `(k - 1)`-subsets of the rest of `α`. -/
theorem card_kneserStar (hk : 1 ≤ k) (a : α) :
    #(kneserStar k a) = (Fintype.card α - 1).choose (k - 1) := by
  have hj (t : Finset α) (ht : t ∈ powersetCard (k - 1) (univ.erase a)) :
      (insert a t).card = k := by
    have ht' := mem_powersetCard.mp ht
    rw [card_insert_of_notMem fun h ↦ by simpa using ht'.1 h, ht'.2]
    omega
  rw [← card_univ, ← card_erase_of_mem (mem_univ a), ← card_powersetCard]
  refine card_bij' (fun s _ ↦ (s : Finset α).erase a) (fun t ht ↦ ⟨insert a t, hj t ht⟩)
    (fun s hs ↦ ?_) (fun t ht ↦ ?_) (fun s hs ↦ ?_) (fun t ht ↦ ?_)
  · rw [mem_kneserStar] at hs
    have hcard : (s : Finset α).card = k := s.property
    rw [mem_powersetCard, card_erase_of_mem hs, hcard]
    exact ⟨fun x hx ↦ mem_erase.mpr ⟨ne_of_mem_erase hx, mem_univ _⟩, rfl⟩
  · rw [mem_kneserStar]
    exact mem_insert_self a t
  · rw [mem_kneserStar] at hs
    exact Subtype.ext (insert_erase hs)
  · exact erase_insert fun h ↦ by simpa using (mem_powersetCard.mp ht).1 h

/-- For `1 ≤ k < |α|`, distinct points have distinct stars in `KG(α, k)`: some `k`-subset
contains one of the points and not the other. -/
theorem kneserStar_injective (hk : 1 ≤ k) (hkα : k < Fintype.card α) :
    Function.Injective (kneserStar (α := α) k) := by
  intro a b hab
  by_contra hne
  obtain ⟨u, hau, hub, hu⟩ := exists_subsuperset_card_eq (n := k)
    (singleton_subset_iff.mpr (mem_erase.mpr ⟨hne, mem_univ a⟩)) (by simpa using hk)
    (by rw [card_erase_of_mem (mem_univ b), card_univ]; omega)
  have hs : (⟨u, hu⟩ : {s : Finset α | s.card = k}) ∈ kneserStar k a :=
    mem_kneserStar.mpr (hau (mem_singleton_self a))
  rw [hab, mem_kneserStar] at hs
  exact notMem_erase b univ (hub hs)

/-- The stars of `2`-subsets through two different points share at most one vertex, the
`2`-subset of the two points. -/
theorem card_inter_kneserStar_two_le_one {a b : α} (hab : a ≠ b) :
    #(kneserStar 2 a ∩ kneserStar 2 b) ≤ 1 := by
  rw [card_le_one]
  intro s hs t ht
  simp only [mem_inter, mem_kneserStar] at hs ht
  exact Subtype.ext ((eq_pair_of_card_eq_two_of_mem s.property hab hs.1 hs.2).trans
    (eq_pair_of_card_eq_two_of_mem t.property hab ht.1 ht.2).symm)

/-- A coclique of `KG(α, 2)` with at least four members lies in a star: four or more pairwise
intersecting `2`-subsets have a common point. Three need not, as the triangle `{ab, bc, ca}`
shows. -/
theorem exists_subset_kneserStar_two {S : Finset {s : Finset α | s.card = 2}}
    (hS : (kneserGraph α 2).IsIndepSet (S : Set {s : Finset α | s.card = 2}))
    (hcard : 4 ≤ #S) : ∃ a : α, S ⊆ kneserStar 2 a := by
  have hint {A B : {s : Finset α | s.card = 2}} (hA : A ∈ S) (hB : B ∈ S) :
      ∃ a ∈ (A : Finset α), a ∈ (B : Finset α) := by
    refine not_disjoint_iff.mp fun hd ↦ ?_
    by_cases he : A = B
    · subst B
      have hA2 : (A : Finset α).card = 2 := A.property
      rw [(disjoint_self_iff_empty _).mp hd, card_empty] at hA2
      exact absurd hA2 (by decide)
    · exact hS hA hB he (kneserGraph_adj.mpr ⟨he, hd⟩)
  obtain ⟨A, hA, B, hB, hAB⟩ := one_lt_card.mp (by omega : 1 < #S)
  obtain ⟨a, haA, haB⟩ := hint hA hB
  by_cases hstar : S ⊆ kneserStar 2 a
  · exact ⟨a, hstar⟩
  obtain ⟨b, hb⟩ := card_eq_one.mp (by rw [card_erase_of_mem haA, A.property] :
    ((A : Finset α).erase a).card = 1)
  obtain ⟨c, hc⟩ := card_eq_one.mp (by rw [card_erase_of_mem haB, B.property] :
    ((B : Finset α).erase a).card = 1)
  have hb' := mem_erase.mp (hb.symm ▸ mem_singleton_self b)
  have hc' := mem_erase.mp (hc.symm ▸ mem_singleton_self c)
  have hAe := eq_pair_of_card_eq_two_of_mem A.property hb'.1.symm haA hb'.2
  have hBe := eq_pair_of_card_eq_two_of_mem B.property hc'.1.symm haB hc'.2
  have hbc : b ≠ c := fun h ↦ hAB (Subtype.ext (by rw [hAe, hBe, h]))
  -- A member of `S` avoiding `a` meets both `A = {a, b}` and `B = {a, c}`, so it is `{b, c}`.
  have hbc_mem {D : {s : Finset α | s.card = 2}} (hD : D ∈ S) (ha : a ∉ (D : Finset α)) :
      b ∈ (D : Finset α) ∧ c ∈ (D : Finset α) := by
    obtain ⟨x, hxA, hxD⟩ := hint hA hD
    obtain ⟨y, hyB, hyD⟩ := hint hB hD
    have hx : x = a ∨ x = b := by simpa [hAe] using hxA
    have hy : y = a ∨ y = c := by simpa [hBe] using hyB
    exact ⟨(hx.resolve_left fun h ↦ ha (h ▸ hxD)) ▸ hxD,
      (hy.resolve_left fun h ↦ ha (h ▸ hyD)) ▸ hyD⟩
  obtain ⟨C, hC, hCa⟩ := not_subset.mp hstar
  have hCa' : a ∉ (C : Finset α) := fun h ↦ hCa (mem_kneserStar.mpr h)
  have hCe := eq_pair_of_card_eq_two_of_mem C.property hbc (hbc_mem hC hCa').1
    (hbc_mem hC hCa').2
  -- Hence `S ⊆ {A, B, C}`, which has at most three members.
  have hsub : S ⊆ {A, B, C} := by
    intro D hD
    by_cases haD : a ∈ (D : Finset α)
    · obtain ⟨v, hvC, hvD⟩ := hint hC hD
      obtain rfl | rfl : v = b ∨ v = c := by rwa [hCe, mem_insert, mem_singleton] at hvC
      · simp [Subtype.ext
          ((eq_pair_of_card_eq_two_of_mem D.property hb'.1.symm haD hvD).trans hAe.symm)]
      · simp [Subtype.ext
          ((eq_pair_of_card_eq_two_of_mem D.property hc'.1.symm haD hvD).trans hBe.symm)]
    · simp [Subtype.ext ((eq_pair_of_card_eq_two_of_mem D.property hbc (hbc_mem hD haD).1
        (hbc_mem hD haD).2).trans hCe.symm)]
  have := (card_le_card hsub).trans card_le_three
  omega

/-- For `|α| ≥ 5`, the cocliques of `KG(α, 2)` with `|α| - 1` members are the stars: four or
more pairwise intersecting `2`-subsets have a common point. -/
theorem exists_eq_kneserStar_of_isIndepSet_kneserGraph_two {S : Finset {s : Finset α | s.card = 2}}
    (hS : (kneserGraph α 2).IsIndepSet (S : Set {s : Finset α | s.card = 2}))
    (hv : 5 ≤ Fintype.card α) (hcard : #S = Fintype.card α - 1) : ∃ a, S = kneserStar 2 a := by
  obtain ⟨a, ha⟩ := exists_subset_kneserStar_two hS (by omega)
  exact ⟨a, eq_of_subset_of_card_le ha (by rw [card_kneserStar one_le_two, hcard]; simp)⟩

end Star

/-- A coclique of `KG(α, k)` has at most `binom(|α| - 1, k - 1)` members when `2k ≤ |α|`. For
`k ≥ 1` this is Mathlib's Erdős–Ko–Rado theorem for intersecting families of `k`-subsets of
`Fin |α|`; for `k = 0` the graph has the single vertex `∅`. -/
theorem card_le_of_isIndepSet_kneserGraph (hv : 2 * k ≤ Fintype.card α)
    {S : Finset {s : Finset α | s.card = k}} (hS : (kneserGraph α k).IsIndepSet (S : Set _)) :
    #S ≤ (Fintype.card α - 1).choose (k - 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [Nat.zero_sub, Nat.choose_zero_right]
    exact card_le_one_of_subsingleton S
  let e := Fintype.equivFin α
  let f : {s : Finset α | s.card = k} ↪ Finset (Fin (Fintype.card α)) :=
    ⟨fun s ↦ (s : Finset α).map e.toEmbedding, fun _ _ h ↦ Subtype.ext (map_injective _ h)⟩
  have hInt : (↑(S.map f) : Set (Finset (Fin (Fintype.card α)))).Intersecting := by
    intro s hs t ht hst
    obtain ⟨s, hsS, rfl⟩ := mem_map.mp (mem_coe.mp hs)
    obtain ⟨t, htS, rfl⟩ := mem_map.mp (mem_coe.mp ht)
    have hd : Disjoint (s : Finset α) t := (disjoint_map e.toEmbedding).mp hst
    have hadj := (kneserGraph_adj_iff_disjoint hk).mpr hd
    exact hS hsS htS hadj.ne hadj
  have hSize : (↑(S.map f) : Set (Finset (Fin (Fintype.card α)))).Sized k := by
    intro t ht
    obtain ⟨s, -, rfl⟩ := mem_map.mp (mem_coe.mp ht)
    exact (card_map e.toEmbedding).trans s.property
  simpa only [card_map] using erdos_ko_rado hInt hSize (by omega : k ≤ Fintype.card α / 2)

/-- **Erdős–Ko–Rado** in Kneser form: for `2k ≤ |α|`, the independence number of `KG(α, k)` is
`binom(|α| - 1, k - 1)`. For `k ≥ 1` a star attains it; for `k = 0` the graph has the single
vertex `∅`. -/
theorem indepNum_kneserGraph (hv : 2 * k ≤ Fintype.card α) :
    (kneserGraph α k).indepNum = (Fintype.card α - 1).choose (k - 1) := by
  obtain ⟨S, hS⟩ := (kneserGraph α k).exists_isNIndepSet_indepNum
  refine le_antisymm (hS.card_eq ▸ card_le_of_isIndepSet_kneserGraph hv hS.isIndepSet) ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [Nat.zero_sub, Nat.choose_zero_right]
    exact (card_singleton default).symm.le.trans
      (IsIndepSet.card_le_indepNum (coe_singleton _ ▸ Set.subsingleton_singleton.pairwise _))
  obtain ⟨a⟩ : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  classical
  exact card_kneserStar hk a ▸ (isIndepSet_kneserStar a).card_le_indepNum

/-- The Petersen graph `KG(5, 2)` has independence number `binom(4, 1) = 4`. -/
@[simp]
theorem indepNum_petersenGraph : petersenGraph.indepNum = 4 := by
  rw [indepNum_kneserGraph (by simp)]
  simp

end TauCeti
