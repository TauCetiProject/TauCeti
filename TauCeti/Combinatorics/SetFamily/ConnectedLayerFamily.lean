/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SetFamily.Compression.Down
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Set.Pairwise.Basic
import Mathlib.Order.Interval.Finset.Nat

/-!
# Connected layer families

A connected layer family of rank `d` and length `N` on a finite ground set `V` is a sequence of
layers `L 0, ..., L N` of `d`-element subsets of `V` such that each layer is nonempty, no set lies
in two layers, and for every finite set `S` the layers with a member that contains `S` are
consecutive. The values `L i` for `i > N` play no role. These families abstract the facet
structure that the classical diameter bounds of Larman and of Kalai and Kleitman for polytope
graphs use.

The link of a family at an element `e` has as layer `i` the sets `A \ {e}` for the members `A` of
`L i` that contain `e`; this is Mathlib's `Finset.memberSubfamily e (L i)`.

## Main definitions

* `Finset.IsConnectedLayerFamily V d N L`: `L` is a connected layer family of rank `d` and
  length `N` on `V`.

## Main statements

* `Finset.isConnectedLayerFamily_zero_iff`: the families of length `0` are the nonempty
  subfamilies of `V.powersetCard d`.
* `Finset.IsConnectedLayerFamily.memberSubfamily`: if `e` lies in a member of every layer of a
  connected layer family of rank `d + 1` on `V`, the link at `e` is a connected layer family of
  rank `d` and the same length on `V.erase e`.
* `TauCeti.exists_isConnectedLayerFamily_length_sub`: for `0 < d ≤ n` there is a connected
  layer family of rank `d` and length `n - d` on `Fin n`.

## References

* F. Santos, *Recent progress on the combinatorial diameter of polytopes and simplicial
  complexes*, TOP 21 (2013), 426-460; arXiv:1307.5900v1. Def 3.3 and §3.4 for the definition,
  Prop 3.6 for the link.
* F. Eisenbrand, N. Hähnle, A. Razborov and T. Rothvoß, *Diameter of polyhedra: limits of
  abstraction*, Math. Oper. Res. 35 (2010), 786-794 (doi:10.1287/moor.1100.0470). They
  introduced connected layer families.
-/

public section

namespace Finset

variable {α : Type*}

/-- A connected layer family of rank `d` and length `N` on the ground set `V`: each of the
layers `L 0, ..., L N` is a nonempty subfamily of `V.powersetCard d`, a set belongs to at most
one of them, and for every finite set `S` and `i ≤ j ≤ k ≤ N`, if members of `L i` and of `L k`
contain `S`, so does a member of `L j`. The layers `L i` for `i > N` play no role. -/
structure IsConnectedLayerFamily (V : Finset α) (d N : ℕ) (L : ℕ → Finset (Finset α)) :
    Prop where
  /-- Each layer `L i` with `i ≤ N` is nonempty. -/
  layer_nonempty : ∀ i ≤ N, (L i).Nonempty
  /-- The members of each layer `L i` with `i ≤ N` are `d`-element subsets of `V`. -/
  layer_subset : ∀ i ≤ N, L i ⊆ V.powersetCard d
  /-- A set belongs to at most one of the layers `L 0, ..., L N`. -/
  layer_unique : ∀ A : Finset α, ∀ i ≤ N, ∀ j ≤ N, A ∈ L i → A ∈ L j → i = j
  /-- The interval condition: if members of `L i` and of `L k` contain `S`, then for
  `i ≤ j ≤ k ≤ N` a member of `L j` contains `S`. -/
  star_interval : ∀ S : Finset α, ∀ i j k, i ≤ j → j ≤ k → k ≤ N →
    (∃ A ∈ L i, S ⊆ A) → (∃ C ∈ L k, S ⊆ C) → ∃ B ∈ L j, S ⊆ B

namespace IsConnectedLayerFamily

variable {V A : Finset α} {d N i : ℕ} {L : ℕ → Finset (Finset α)}

/-- A member of a layer `L i` with `i ≤ N` has `d` elements. -/
theorem card_eq_of_mem (hL : V.IsConnectedLayerFamily d N L) (hi : i ≤ N) (hA : A ∈ L i) :
    #A = d :=
  (mem_powersetCard.1 (hL.layer_subset i hi hA)).2

/-- A member of a layer `L i` with `i ≤ N` is a subset of the ground set. -/
theorem subset_of_mem (hL : V.IsConnectedLayerFamily d N L) (hi : i ≤ N) (hA : A ∈ L i) :
    A ⊆ V :=
  (mem_powersetCard.1 (hL.layer_subset i hi hA)).1

/-- The layers `L 0, ..., L N` are pairwise disjoint. -/
theorem pairwiseDisjoint (hL : V.IsConnectedLayerFamily d N L) :
    (Set.Iic N).PairwiseDisjoint L := fun i hi j hj hij =>
  disjoint_left.2 fun A hAi hAj => hij (hL.layer_unique A i hi j hj hAi hAj)

end IsConnectedLayerFamily

/-- A connected layer family of length `0` is a nonempty subfamily of `V.powersetCard d`. -/
theorem isConnectedLayerFamily_zero_iff {V : Finset α} {d : ℕ} {L : ℕ → Finset (Finset α)} :
    V.IsConnectedLayerFamily d 0 L ↔ (L 0).Nonempty ∧ L 0 ⊆ V.powersetCard d := by
  refine ⟨fun hL => ⟨hL.layer_nonempty 0 le_rfl, hL.layer_subset 0 le_rfl⟩,
    fun ⟨hne, hsub⟩ => ⟨fun i hi => ?_, fun i hi => ?_, fun _ i hi j hj _ _ => by omega, ?_⟩⟩
  · rwa [Nat.le_zero.1 hi]
  · rwa [Nat.le_zero.1 hi]
  · intro S i j k hij hjk hk hA _
    obtain rfl : j = 0 := by omega
    obtain rfl : i = 0 := by omega
    exact hA

/-- If `e` lies in a member of every layer of a connected layer family of rank `d + 1` and
length `N` on `V`, then the link at `e`, whose layer `i` is `(L i).memberSubfamily e`, is a
connected layer family of rank `d` and length `N` on `V.erase e`. -/
theorem IsConnectedLayerFamily.memberSubfamily [DecidableEq α] {V : Finset α} {d N : ℕ}
    {L : ℕ → Finset (Finset α)} (hL : V.IsConnectedLayerFamily (d + 1) N L) {e : α}
    (he : ∀ i ≤ N, ∃ A ∈ L i, e ∈ A) :
    (V.erase e).IsConnectedLayerFamily d N (fun i => (L i).memberSubfamily e) := by
  have herase : ∀ {i : ℕ} {B : Finset α}, B ∈ L i → e ∈ B →
      B.erase e ∈ (L i).memberSubfamily e := fun hB heB =>
    mem_memberSubfamily.2 ⟨by rwa [insert_erase heB], notMem_erase e _⟩
  refine ⟨fun i hi => ?_, fun i hi X hX => ?_, fun X i hi j hj hXi hXj => ?_, ?_⟩
  · obtain ⟨A, hA, heA⟩ := he i hi
    exact ⟨_, herase hA heA⟩
  · obtain ⟨hX, heX⟩ := mem_memberSubfamily.1 hX
    have hcard := hL.card_eq_of_mem hi hX
    rw [card_insert_of_notMem heX] at hcard
    refine mem_powersetCard.2 ⟨subset_erase.2 ⟨?_, heX⟩, by omega⟩
    exact (subset_insert e X).trans (hL.subset_of_mem hi hX)
  · exact hL.layer_unique _ i hi j hj (mem_memberSubfamily.1 hXi).1 (mem_memberSubfamily.1 hXj).1
  · rintro S i j k hij hjk hk ⟨A, hA, hSA⟩ ⟨C, hC, hSC⟩
    rw [mem_memberSubfamily] at hA hC
    obtain ⟨B, hB, hSB⟩ := hL.star_interval (insert e S) i j k hij hjk hk
      ⟨_, hA.1, insert_subset_insert e hSA⟩ ⟨_, hC.1, insert_subset_insert e hSC⟩
    have heB : e ∈ B := hSB (mem_insert_self e S)
    exact ⟨_, herase hB heB,
      subset_erase.2 ⟨(subset_insert e S).trans hSB, fun heS => hA.2 (hSA heS)⟩⟩

end Finset

namespace TauCeti

open Finset

/-- For `0 < d ≤ n` there is a connected layer family of rank `d` and length `n - d` on `Fin n`:
for `i ≤ n - d`, layer `i` holds the single window `{x | i ≤ x < i + d}`. -/
theorem exists_isConnectedLayerFamily_length_sub {n d : ℕ} (hd₀ : 0 < d) (hdle : d ≤ n) :
    ∃ L : ℕ → Finset (Finset (Fin n)),
      (univ : Finset (Fin n)).IsConnectedLayerFamily d (n - d) L := by
  set W : ℕ → Finset (Fin n) := fun i => {x | i ≤ (x : ℕ) ∧ (x : ℕ) < i + d} with hW
  have hmem : ∀ i (x : Fin n), x ∈ W i ↔ i ≤ (x : ℕ) ∧ (x : ℕ) < i + d := fun _ _ => by
    simp [hW]
  have hself : ∀ i (hi : i ≤ n - d), (⟨i, by omega⟩ : Fin n) ∈ W i := fun i _ =>
    (hmem i _).2 ⟨le_rfl, Nat.lt_add_of_pos_right hd₀⟩
  refine ⟨fun i => {W i}, fun i _ => singleton_nonempty _, fun i hi => ?_, ?_, ?_⟩
  · have hmap : (W i).map Fin.valEmbedding = Ico i (i + d) := by
      ext m
      simp only [mem_map, Fin.valEmbedding_apply, mem_Ico, hmem]
      refine ⟨?_, fun hm => ⟨⟨m, by omega⟩, hm, rfl⟩⟩
      rintro ⟨x, hx, rfl⟩
      exact hx
    rw [singleton_subset_iff, mem_powersetCard, ← card_map Fin.valEmbedding, hmap, Nat.card_Ico]
    exact ⟨subset_univ _, by omega⟩
  · intro A i hi j hj hAi hAj
    have hij : W i = W j := (mem_singleton.1 hAi).symm.trans (mem_singleton.1 hAj)
    have h1 : j ≤ i ∧ i < j + d := (hmem j _).1 (hij ▸ hself i hi)
    have h2 : i ≤ j ∧ j < i + d := (hmem i _).1 (hij ▸ hself j hj)
    omega
  · rintro S i j k hij hjk - ⟨A, hA, hSA⟩ ⟨C, hC, hSC⟩
    rw [mem_singleton] at hA hC
    subst hA hC
    refine ⟨W j, mem_singleton_self _, fun x hx => ?_⟩
    have hxi := (hmem i x).1 (hSA hx)
    have hxk := (hmem k x).1 (hSC hx)
    rw [hmem]
    omega

end TauCeti
