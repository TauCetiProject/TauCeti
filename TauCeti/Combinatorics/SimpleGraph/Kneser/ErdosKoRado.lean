/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import TauCeti.Combinatorics.SimpleGraph.Kneser
import Mathlib.Combinatorics.SetFamily.KruskalKatona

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

end Star

/-- A coclique of `KG(α, k)` has at most `binom(|α| - 1, k - 1)` members when `2k ≤ |α|`. For
`k ≥ 1` this is Mathlib's Erdős–Ko–Rado theorem for intersecting families of `k`-subsets of
`Fin |α|`; for `k = 0` the graph has the single vertex `∅`. -/
theorem card_le_of_isIndepSet_kneserGraph (hv : 2 * k ≤ Fintype.card α)
    {S : Finset {s : Finset α | s.card = k}} (hS : (kneserGraph α k).IsIndepSet (S : Set _)) :
    #S ≤ (Fintype.card α - 1).choose (k - 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [Nat.zero_sub, Nat.choose_zero_right]
    exact card_le_one.mpr fun a _ b _ ↦
      Subtype.ext ((card_eq_zero.mp a.property).trans (card_eq_zero.mp b.property).symm)
  let e := Fintype.equivFin α
  let f : {s : Finset α | s.card = k} ↪ Finset (Fin (Fintype.card α)) :=
    ⟨fun s ↦ (s : Finset α).map e.toEmbedding, fun _ _ h ↦ Subtype.ext (map_injective _ h)⟩
  have hInt : (↑(S.map f) : Set (Finset (Fin (Fintype.card α)))).Intersecting := by
    intro s hs t ht hst
    obtain ⟨s, hsS, rfl⟩ := mem_map.mp (mem_coe.mp hs)
    obtain ⟨t, htS, rfl⟩ := mem_map.mp (mem_coe.mp ht)
    have hd : Disjoint (s : Finset α) t := (disjoint_map e.toEmbedding).mp hst
    by_cases heq : s = t
    · subst t
      have hzero : (s : Finset α).card = 0 := card_eq_zero.mpr (disjoint_self_iff_empty _ |>.mp hd)
      have hcard : (s : Finset α).card = k := s.property
      omega
    · exact hS hsS htS heq (kneserGraph_adj.mpr ⟨heq, hd⟩)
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
    exact (card_singleton (⟨∅, card_empty⟩ : {s : Finset α | s.card = 0})).symm.le.trans
      (IsIndepSet.card_le_indepNum (coe_singleton _ ▸ Set.subsingleton_singleton.pairwise _))
  obtain ⟨a⟩ : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  classical
  exact card_kneserStar hk a ▸ (isIndepSet_kneserStar a).card_le_indepNum

end TauCeti
