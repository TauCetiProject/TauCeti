/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SetFamily.Compression.Down
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.IntervalCases
import TauCeti.Data.Fin.PrefixCount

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
* `TauCeti.exists_isConnectedLayerFamily_fin_four_two_three`: there is a connected layer family
  of rank `2` and length `3 > 4 - 2` on `Fin 4`, so `n - d` is not the largest length.
* `Finset.IsConnectedLayerFamily.of_subset`, `Finset.IsConnectedLayerFamily.of_le`,
  `Finset.IsConnectedLayerFamily.shift`: restriction to a ground set containing the members, to
  the first layers and to the last layers, reindexed from `0`.
* `Finset.IsConnectedLayerFamily.reverse`: the layers in reverse order.
* `Finset.IsConnectedLayerFamily.of_le_blockUnion`: the first `t + 1` layers as a family on the
  union `TauCeti.blockUnion L t` of their members.
* `Finset.IsConnectedLayerFamily.length_add_one_le_choose`: choosing one member per layer,
  `N + 1 ≤ C(n, d)`.

The proof of `TauCeti.exists_isConnectedLayerFamily_length_sub` takes as layer `i`, for
`i ≤ n - d`, the single window `{x | i ≤ x < i + d}`.

The Larman–Barnette bound is in
`TauCeti.Combinatorics.SetFamily.ConnectedLayerFamily.Larman`, and the Kalai–Kleitman bound in
`TauCeti.Combinatorics.SetFamily.ConnectedLayerFamily.KalaiKleitman`.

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
@[simp]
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

variable {α : Type*}

/-- The union of the members of the layers `L 0, …, L t`, that is, the set of the elements used by
the first `t + 1` layers. -/
def blockUnion [DecidableEq α] (L : ℕ → Finset (Finset α)) (t : ℕ) : Finset α :=
  (range (t + 1)).biUnion fun i ↦ (L i).biUnion id

/-- The elements of the union of the first layers are those lying in a member of one of them. -/
@[simp]
theorem mem_blockUnion [DecidableEq α] {L : ℕ → Finset (Finset α)} {t : ℕ} {x : α} :
    x ∈ blockUnion L t ↔ ∃ i ≤ t, ∃ A ∈ L i, x ∈ A := by
  simp [blockUnion, Nat.lt_succ_iff]

/-- A member of `L i` with `i ≤ t` is contained in the union of the first `t + 1` layers. -/
theorem subset_blockUnion [DecidableEq α] {L : ℕ → Finset (Finset α)} {i t : ℕ} (hi : i ≤ t)
    {A : Finset α} (hA : A ∈ L i) : A ⊆ blockUnion L t :=
  fun _ hx ↦ mem_blockUnion.2 ⟨i, hi, A, hA, hx⟩

/-- For `0 < d ≤ n` there is a connected layer family of rank `d` and length `n - d` on `Fin n`. -/
theorem exists_isConnectedLayerFamily_length_sub {n d : ℕ} (hd₀ : 0 < d) (hdle : d ≤ n) :
    ∃ L : ℕ → Finset (Finset (Fin n)),
      (univ : Finset (Fin n)).IsConnectedLayerFamily d (n - d) L := by
  set W : ℕ → Finset (Fin n) := fun i => {x | i ≤ (x : ℕ) ∧ (x : ℕ) < i + d} with hW
  have hmem : ∀ i (x : Fin n), x ∈ W i ↔ i ≤ (x : ℕ) ∧ (x : ℕ) < i + d := fun _ _ => by
    simp [hW]
  have hself : ∀ i (hi : i ≤ n - d), (⟨i, by omega⟩ : Fin n) ∈ W i := fun i _ =>
    (hmem i _).2 ⟨le_rfl, Nat.lt_add_of_pos_right hd₀⟩
  refine ⟨fun i => {W i}, fun i _ => singleton_nonempty _, fun i hi => ?_, ?_, ?_⟩
  · rw [singleton_subset_iff, mem_powersetCard]
    exact ⟨subset_univ _, (Fin.card_filter_le_val_lt n i (i + d)).trans (by omega)⟩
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

/-- There is a connected layer family of rank `2` and length `3` on `Fin 4`, namely
`{01} | {13, 02} | {03, 12} | {23}`, writing `ab` for `{a, b}`. Its length exceeds the length
`4 - 2` of the window families of `TauCeti.exists_isConnectedLayerFamily_length_sub`, so `n - d`
is not an upper bound for the length of a connected layer family of rank `d` on `n` points. -/
theorem exists_isConnectedLayerFamily_fin_four_two_three :
    ∃ L : ℕ → Finset (Finset (Fin 4)), (univ : Finset (Fin 4)).IsConnectedLayerFamily 2 3 L := by
  refine ⟨fun
    | 0 => {{0, 1}}
    | 1 => {{1, 3}, {0, 2}}
    | 2 => {{0, 3}, {1, 2}}
    | _ => {{2, 3}}, fun i hi => ?_, fun i hi => ?_, fun A i hi j hj => ?_,
    fun S i j k hij hjk hk => ?_⟩
  · interval_cases i <;> decide
  · interval_cases i <;> decide
  · interval_cases i <;> interval_cases j <;> revert A <;> decide
  · interval_cases k <;> interval_cases j <;> interval_cases i <;> revert S <;> decide

end TauCeti

namespace Finset.IsConnectedLayerFamily

open TauCeti

variable {α : Type*} {V : Finset α} {d N : ℕ} {L : ℕ → Finset (Finset α)}

/-- The interval condition for a single element: if `x` lies in a member of `L i` and in a member
of `L k`, it lies in a member of `L j` for `i ≤ j ≤ k`. -/
theorem exists_mem_of_le (hL : V.IsConnectedLayerFamily d N L) {x : α} {i j k : ℕ} (hij : i ≤ j)
    (hjk : j ≤ k) (hk : k ≤ N) (hi : ∃ A ∈ L i, x ∈ A) (hk' : ∃ C ∈ L k, x ∈ C) :
    ∃ B ∈ L j, x ∈ B := by
  obtain ⟨A, hA, hxA⟩ := hi
  obtain ⟨C, hC, hxC⟩ := hk'
  obtain ⟨B, hB, hxB⟩ := hL.star_interval {x} i j k hij hjk hk
    ⟨A, hA, singleton_subset_iff.2 hxA⟩ ⟨C, hC, singleton_subset_iff.2 hxC⟩
  exact ⟨B, hB, singleton_subset_iff.1 hxB⟩

/-- A connected layer family is one on any ground set containing all members of its layers. -/
theorem of_subset (hL : V.IsConnectedLayerFamily d N L) {W : Finset α}
    (hW : ∀ i ≤ N, ∀ A ∈ L i, A ⊆ W) : W.IsConnectedLayerFamily d N L where
  layer_nonempty := hL.layer_nonempty
  layer_subset i hi A hA := mem_powersetCard.2 ⟨hW i hi A hA, hL.card_eq_of_mem hi hA⟩
  layer_unique := hL.layer_unique
  star_interval := hL.star_interval

/-- The first `M + 1` layers of a connected layer family of length `N ≥ M` form a connected layer
family of length `M`. -/
theorem of_le (hL : V.IsConnectedLayerFamily d N L) {M : ℕ} (hM : M ≤ N) :
    V.IsConnectedLayerFamily d M L where
  layer_nonempty i hi := hL.layer_nonempty i (hi.trans hM)
  layer_subset i hi := hL.layer_subset i (hi.trans hM)
  layer_unique A i hi j hj := hL.layer_unique A i (hi.trans hM) j (hj.trans hM)
  star_interval S i j k hij hjk hk := hL.star_interval S i j k hij hjk (hk.trans hM)

/-- The union of the first `t + 1 ≤ N + 1` layers of a connected layer family of length `N` is
contained in the ground set. -/
theorem blockUnion_subset [DecidableEq α] (hL : V.IsConnectedLayerFamily d N L) {t : ℕ}
    (ht : t ≤ N) : blockUnion L t ⊆ V := fun _ hx ↦ by
  obtain ⟨i, hi, A, hA, hxA⟩ := mem_blockUnion.1 hx
  exact hL.subset_of_mem (hi.trans ht) hA hxA

/-- The first `t + 1` layers of a connected layer family of length `N ≥ t` form a connected layer
family of length `t` on the union of their members. -/
theorem of_le_blockUnion [DecidableEq α] (hL : V.IsConnectedLayerFamily d N L) {t : ℕ}
    (ht : t ≤ N) : (blockUnion L t).IsConnectedLayerFamily d t L :=
  (hL.of_le ht).of_subset fun _ hi _ hA ↦ subset_blockUnion hi hA

/-- The layers `L s, …, L N` of a connected layer family, reindexed from `0`, form a connected
layer family of length `N - s`. -/
theorem shift (hL : V.IsConnectedLayerFamily d N L) {s : ℕ} (hs : s ≤ N) :
    V.IsConnectedLayerFamily d (N - s) (fun i ↦ L (s + i)) where
  layer_nonempty i hi := hL.layer_nonempty (s + i) (by omega)
  layer_subset i hi := hL.layer_subset (s + i) (by omega)
  layer_unique A i hi j hj hAi hAj := by
    have := hL.layer_unique A (s + i) (by omega) (s + j) (by omega) hAi hAj
    omega
  star_interval S i j k hij hjk hk := hL.star_interval S (s + i) (s + j) (s + k) (by omega)
    (by omega) (by omega)

/-- The layers of a connected layer family of length `N` in reverse order, `L N, …, L 0`, form a
connected layer family of length `N`. -/
theorem reverse (hL : V.IsConnectedLayerFamily d N L) :
    V.IsConnectedLayerFamily d N (fun i ↦ L (N - i)) where
  layer_nonempty i _ := hL.layer_nonempty (N - i) (Nat.sub_le N i)
  layer_subset i _ := hL.layer_subset (N - i) (Nat.sub_le N i)
  layer_unique A i hi j hj hAi hAj := by
    have := hL.layer_unique A (N - i) (Nat.sub_le N i) (N - j) (Nat.sub_le N j) hAi hAj
    omega
  star_interval S i j k hij hjk hk hA hC :=
    hL.star_interval S (N - k) (N - j) (N - i) (by omega) (by omega) (Nat.sub_le N i) hC hA

/-- Choosing a member in each layer, the length `N` of a connected layer family of rank `d` on
`n` points satisfies `N + 1 ≤ C(n, d)`. -/
theorem length_add_one_le_choose (hL : V.IsConnectedLayerFamily d N L) :
    N + 1 ≤ V.card.choose d := by
  choose! A hA using hL.layer_nonempty
  rw [← card_powersetCard, ← card_range (N + 1)]
  refine card_le_card_of_injOn A (fun i hi ↦ ?_) fun i hi j hj hij ↦ ?_
  · have hi' := Nat.lt_succ_iff.1 (mem_range.1 hi)
    exact hL.layer_subset i hi' (hA i hi')
  · have hi' := Nat.lt_succ_iff.1 (mem_range.1 hi)
    have hj' := Nat.lt_succ_iff.1 (mem_range.1 hj)
    exact hL.layer_unique (A i) i hi' j hj' (hA i hi') (hij ▸ hA j hj')

end Finset.IsConnectedLayerFamily
