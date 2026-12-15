/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Fin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Choose.Basic

/-!
# Connected layer families

A *connected layer family* of rank `d` and length `N` on a finite ground set `V` is a sequence
`L : ℕ → Finset (Finset α)` whose layers `L 0, …, L N` are nonempty families of `d`-element
subsets of `V`, such that no set lies in two of these layers, and such that for every finite set
`S`, the layers having a member that contains `S` are consecutive. This is the abstract setting,
due to Eisenbrand, Hähnle, Razborov and Rothvoß, in which the Larman and Kalai–Kleitman bounds on
diameters of polytope graphs hold.

This file defines connected layer families and their links: the link of `L` at an element `e`
lying in a member of every layer is a connected layer family of rank one less on `V \ {e}`. A
connected layer family restricts to any ground set containing its members, to any initial segment
of its layers, also as a family on the union of the members of these layers, and to any final
segment, reindexed from `0`. Choosing one member in each layer
shows that the length `N` satisfies `N + 1 ≤ C(n, d)`. For `1 ≤ d ≤ n`, the windows
`{i, …, i + d - 1}` of `Fin n`, one per layer, form a connected layer family of length `n - d`.

## Main declarations

* `TauCeti.IsConnectedLayerFamily`: connected layer families;
* `TauCeti.layerLink`, `TauCeti.IsConnectedLayerFamily.layerLink`: the link at an element;
* `TauCeti.blockUnion`: the union of the members of the first layers;
* `TauCeti.IsConnectedLayerFamily.of_subset`, `TauCeti.IsConnectedLayerFamily.of_le`,
  `TauCeti.IsConnectedLayerFamily.shift`: restriction to a smaller ground set, to the first layers
  and to the last layers;
* `TauCeti.IsConnectedLayerFamily.of_le_blockUnion`: the first `t + 1` layers as a family on the
  union of their members;
* `TauCeti.IsConnectedLayerFamily.length_add_one_le_choose`: `N + 1 ≤ C(n, d)`;
* `TauCeti.exists_isConnectedLayerFamily_length_sub`: families of length `n - d`.

## References

* F. Santos, *Recent progress on the combinatorial diameter of polytopes and simplicial
  complexes*, TOP 21 (2013), arXiv:1307.5900, Definition 3.3 and Proposition 3.6.
* F. Eisenbrand, N. Hähnle, A. Razborov, T. Rothvoß, *Diameter of polyhedra: limits of
  abstraction*, Math. Oper. Res. 35 (2010).
-/

public section

namespace TauCeti

open Finset

variable {α : Type*}

/-- A connected layer family of rank `d` and length `N` on the ground set `V`. Each of
`L 0, …, L N` is a nonempty subfamily of `V.powersetCard d`; a set belongs to at most one of
them; and every finite set `S` meets them in an interval: if some member of `L i` and some
member of `L k` contain `S`, then for `i ≤ j ≤ k` so does some member of `L j`. -/
structure IsConnectedLayerFamily (V : Finset α) (d N : ℕ) (L : ℕ → Finset (Finset α)) :
    Prop where
  layer_nonempty : ∀ i ≤ N, (L i).Nonempty
  layer_subset : ∀ i ≤ N, L i ⊆ V.powersetCard d
  layer_unique : ∀ A : Finset α, ∀ i ≤ N, ∀ j ≤ N, A ∈ L i → A ∈ L j → i = j
  star_interval : ∀ S : Finset α, ∀ i j k, i ≤ j → j ≤ k → k ≤ N →
    (∃ A ∈ L i, S ⊆ A) → (∃ C ∈ L k, S ⊆ C) → ∃ B ∈ L j, S ⊆ B

/-- The link of a layered family at an element `e`: layer `i` consists of the sets `A \ {e}` for
the members `A` of `L i` that contain `e`. -/
def layerLink [DecidableEq α] (e : α) (L : ℕ → Finset (Finset α)) : ℕ → Finset (Finset α) :=
  fun i => ((L i).filter (e ∈ ·)).image (Finset.erase · e)

/-- The members of the link at `e` are the sets `A \ {e}` for the members `A` containing `e`. -/
@[simp]
theorem mem_layerLink [DecidableEq α] {e : α} {L : ℕ → Finset (Finset α)} {i : ℕ} {B : Finset α} :
    B ∈ layerLink e L i ↔ ∃ A ∈ L i, e ∈ A ∧ A.erase e = B := by
  simp [layerLink, and_assoc]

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

namespace IsConnectedLayerFamily

variable {V : Finset α} {d N : ℕ} {L : ℕ → Finset (Finset α)}

/-- A member of a layer of a connected layer family has `d` elements. -/
theorem card_eq (hL : IsConnectedLayerFamily V d N L) {i : ℕ} (hi : i ≤ N) {A : Finset α}
    (hA : A ∈ L i) : A.card = d :=
  (mem_powersetCard.1 (hL.layer_subset i hi hA)).2

/-- A member of a layer of a connected layer family is contained in the ground set. -/
theorem subset_ground (hL : IsConnectedLayerFamily V d N L) {i : ℕ} (hi : i ≤ N) {A : Finset α}
    (hA : A ∈ L i) : A ⊆ V :=
  (mem_powersetCard.1 (hL.layer_subset i hi hA)).1

/-- The interval condition for a single element: if `x` lies in a member of `L i` and in a member
of `L k`, it lies in a member of `L j` for `i ≤ j ≤ k`. -/
theorem exists_mem_of_le (hL : IsConnectedLayerFamily V d N L) {x : α} {i j k : ℕ} (hij : i ≤ j)
    (hjk : j ≤ k) (hk : k ≤ N) (hi : ∃ A ∈ L i, x ∈ A) (hk' : ∃ C ∈ L k, x ∈ C) :
    ∃ B ∈ L j, x ∈ B := by
  obtain ⟨A, hA, hxA⟩ := hi
  obtain ⟨C, hC, hxC⟩ := hk'
  obtain ⟨B, hB, hxB⟩ := hL.star_interval {x} i j k hij hjk hk
    ⟨A, hA, singleton_subset_iff.2 hxA⟩ ⟨C, hC, singleton_subset_iff.2 hxC⟩
  exact ⟨B, hB, singleton_subset_iff.1 hxB⟩

/-- A connected layer family is one on any ground set containing all members of its layers. -/
theorem of_subset (hL : IsConnectedLayerFamily V d N L) {W : Finset α}
    (hW : ∀ i ≤ N, ∀ A ∈ L i, A ⊆ W) : IsConnectedLayerFamily W d N L where
  layer_nonempty := hL.layer_nonempty
  layer_subset i hi A hA := mem_powersetCard.2 ⟨hW i hi A hA, hL.card_eq hi hA⟩
  layer_unique := hL.layer_unique
  star_interval := hL.star_interval

/-- The first `M + 1` layers of a connected layer family of length `N ≥ M` form a connected layer
family of length `M`. -/
theorem of_le (hL : IsConnectedLayerFamily V d N L) {M : ℕ} (hM : M ≤ N) :
    IsConnectedLayerFamily V d M L where
  layer_nonempty i hi := hL.layer_nonempty i (hi.trans hM)
  layer_subset i hi := hL.layer_subset i (hi.trans hM)
  layer_unique A i hi j hj := hL.layer_unique A i (hi.trans hM) j (hj.trans hM)
  star_interval S i j k hij hjk hk := hL.star_interval S i j k hij hjk (hk.trans hM)

/-- The union of the first `t + 1 ≤ N + 1` layers of a connected layer family of length `N` is
contained in the ground set. -/
theorem blockUnion_subset [DecidableEq α] (hL : IsConnectedLayerFamily V d N L) {t : ℕ}
    (ht : t ≤ N) : blockUnion L t ⊆ V := fun _ hx ↦ by
  obtain ⟨i, hi, A, hA, hxA⟩ := mem_blockUnion.1 hx
  exact hL.subset_ground (hi.trans ht) hA hxA

/-- The first `t + 1` layers of a connected layer family of length `N ≥ t` form a connected layer
family of length `t` on the union of their members. -/
theorem of_le_blockUnion [DecidableEq α] (hL : IsConnectedLayerFamily V d N L) {t : ℕ}
    (ht : t ≤ N) : IsConnectedLayerFamily (blockUnion L t) d t L :=
  (hL.of_le ht).of_subset fun _ hi _ hA ↦ subset_blockUnion hi hA

/-- The layers `L s, …, L N` of a connected layer family, reindexed from `0`, form a connected
layer family of length `N - s`. -/
theorem shift (hL : IsConnectedLayerFamily V d N L) {s : ℕ} (hs : s ≤ N) :
    IsConnectedLayerFamily V d (N - s) (fun i ↦ L (s + i)) where
  layer_nonempty i hi := hL.layer_nonempty (s + i) (by omega)
  layer_subset i hi := hL.layer_subset (s + i) (by omega)
  layer_unique A i hi j hj hAi hAj := by
    have := hL.layer_unique A (s + i) (by omega) (s + j) (by omega) hAi hAj
    omega
  star_interval S i j k hij hjk hk := hL.star_interval S (s + i) (s + j) (s + k) (by omega)
    (by omega) (by omega)

/-- **The link of a connected layer family.** If `e` lies in a member of every layer of a
connected layer family of rank `d + 1` on `V`, the link at `e` is a connected layer family of
rank `d` and the same length on `V \ {e}`. -/
theorem layerLink [DecidableEq α] (hL : IsConnectedLayerFamily V (d + 1) N L) {e : α}
    (he : ∀ i ≤ N, ∃ A ∈ L i, e ∈ A) :
    IsConnectedLayerFamily (V.erase e) d N (TauCeti.layerLink e L) where
  layer_nonempty i hi := by
    obtain ⟨A, hA, heA⟩ := he i hi
    exact ⟨A.erase e, mem_layerLink.2 ⟨A, hA, heA, rfl⟩⟩
  layer_subset i hi B hB := by
    obtain ⟨A, hA, heA, rfl⟩ := mem_layerLink.1 hB
    refine mem_powersetCard.2 ⟨erase_subset_erase e (hL.subset_ground hi hA), ?_⟩
    rw [card_erase_of_mem heA, hL.card_eq hi hA, Nat.add_sub_cancel]
  layer_unique B i hi j hj hBi hBj := by
    obtain ⟨A, hA, heA, rfl⟩ := mem_layerLink.1 hBi
    obtain ⟨A', hA', heA', hAA'⟩ := mem_layerLink.1 hBj
    -- `A` and `A'` both contain `e`, so they are equal
    have h : A' = A := by rw [← insert_erase heA, ← insert_erase heA', hAA']
    exact hL.layer_unique A i hi j hj hA (h ▸ hA')
  star_interval S i j k hij hjk hk := by
    rintro ⟨A', hA', hSA⟩ ⟨C', hC', hSC⟩
    obtain ⟨A, hA, heA, rfl⟩ := mem_layerLink.1 hA'
    obtain ⟨C, hC, heC, rfl⟩ := mem_layerLink.1 hC'
    -- `insert e S` lies in `A` and in `C`, hence in a member `B` of `L j`
    have hS (D : Finset α) (heD : e ∈ D) (hSD : S ⊆ D.erase e) : insert e S ⊆ D :=
      insert_subset heD (hSD.trans (erase_subset e D))
    obtain ⟨B, hB, hSB⟩ := hL.star_interval (insert e S) i j k hij hjk hk
      ⟨A, hA, hS A heA hSA⟩ ⟨C, hC, hS C heC hSC⟩
    have heB : e ∈ B := hSB (mem_insert_self e S)
    refine ⟨B.erase e, mem_layerLink.2 ⟨B, hB, heB, rfl⟩, ?_⟩
    have heS : e ∉ S := fun h ↦ by simpa using hSA h
    exact (subset_erase.2 ⟨(subset_insert e S).trans hSB, heS⟩)

/-- Choosing a member in each layer, the length `N` of a connected layer family of rank `d` on
`n` points satisfies `N + 1 ≤ C(n, d)`. -/
theorem length_add_one_le_choose (hL : IsConnectedLayerFamily V d N L) :
    N + 1 ≤ V.card.choose d := by
  choose! A hA using hL.layer_nonempty
  rw [← card_powersetCard, ← card_range (N + 1)]
  refine card_le_card_of_injOn A (fun i hi ↦ ?_) fun i hi j hj hij ↦ ?_
  · have hi' := Nat.lt_succ_iff.1 (mem_range.1 hi)
    exact hL.layer_subset i hi' (hA i hi')
  · have hi' := Nat.lt_succ_iff.1 (mem_range.1 hi)
    have hj' := Nat.lt_succ_iff.1 (mem_range.1 hj)
    exact hL.layer_unique (A i) i hi' j hj' (hA i hi') (hij ▸ hA j hj')

end IsConnectedLayerFamily

/-- **Families of length `n - d`.** For `0 < d ≤ n` there is a connected layer family of rank
`d` on `n` points of length `n − d`: for `i ≤ n − d`, layer `i` holds the single window
`{i, …, i + d - 1}` of `Fin n`. -/
theorem exists_isConnectedLayerFamily_length_sub {n d : ℕ} (hd₀ : 0 < d) (hdle : d ≤ n) :
    ∃ L : ℕ → Finset (Finset (Fin n)),
      IsConnectedLayerFamily (Finset.univ : Finset (Fin n)) d (n - d) L := by
  -- the window `{i, …, i + d - 1}` of `Fin n`
  let W (i : ℕ) : Finset (Fin n) := univ.filter fun x ↦ i ≤ (x : ℕ) ∧ (x : ℕ) < i + d
  have hmem {i : ℕ} {x : Fin n} : x ∈ W i ↔ i ≤ (x : ℕ) ∧ (x : ℕ) < i + d := by
    simp [W]
  refine ⟨fun i ↦ {W i}, ⟨fun i _ ↦ singleton_nonempty _, fun i hi A hA ↦ ?_,
    fun A i hi j hj hAi hAj ↦ ?_, fun S i j k hij hjk _ ↦ ?_⟩⟩
  · rw [mem_singleton.1 hA, mem_powersetCard]
    refine ⟨subset_univ _, ?_⟩
    -- the values of the window are the interval `[i, i + d)` of `ℕ`
    have h : (W i).map Fin.valEmbedding = Ico i (i + d) := by
      ext y
      simp only [mem_map, Fin.valEmbedding_apply, mem_Ico]
      refine ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hmem.1 hx, fun hy ↦ ⟨⟨y, by omega⟩, hmem.2 hy, rfl⟩⟩
    rw [← card_map, h, Nat.card_Ico, Nat.add_sub_cancel_left]
  · rw [mem_singleton] at hAi hAj
    -- the least element `i` of window `i` lies in window `j`, and conversely
    have hi' : (⟨i, by omega⟩ : Fin n) ∈ A := hAi ▸ hmem.2 ⟨le_rfl, Nat.lt_add_of_pos_right hd₀⟩
    have hj' : (⟨j, by omega⟩ : Fin n) ∈ A := hAj ▸ hmem.2 ⟨le_rfl, Nat.lt_add_of_pos_right hd₀⟩
    rw [hAj, hmem] at hi'
    rw [hAi, hmem] at hj'
    exact le_antisymm hj'.1 hi'.1
  · rintro ⟨A, hA, hSA⟩ ⟨C, hC, hSC⟩
    rw [mem_singleton] at hA hC
    subst hA hC
    refine ⟨W j, mem_singleton_self _, fun x hx ↦ ?_⟩
    have h₁ := hmem.1 (hSA hx)
    have h₂ := hmem.1 (hSC hx)
    exact hmem.2 ⟨by omega, by omega⟩

end TauCeti
