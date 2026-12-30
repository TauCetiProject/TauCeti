/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Perm.FiberSubgroup
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Group.Pointwise.Set.Card
import Mathlib.Data.Finite.Perm
import Mathlib.Data.Finset.Pairwise
import Mathlib.Data.Nat.Log
import Mathlib.GroupTheory.Exponent
import Mathlib.GroupTheory.Perm.ClosureSwap
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Permutation networks

A *switch* on a set `X` is a two-element subset of `X`, and a *layer* is a finite set of pairwise
disjoint switches. Each switch of a layer can be set or not: the *settings* of the layer are the
products of the transpositions of some of its switches. A *permutation network* is a list of
layers, fixed in advance, and it *realises* the products of one setting of each layer. It is
*rearrangeable* when it realises every permutation of `X`.

The settings of a layer `Λ` are the permutations that move every point inside its switch
(`TauCeti.PermutationNetwork.mem_settings_iff`). They form an elementary abelian `2`-group of
order `2 ^ Λ.card`, with one setting for each subset of `Λ`. So a network with `s` switches
realises at most `2 ^ s` permutations, and a rearrangeable network on `X` has at least
`⌈log₂ |X|!⌉` switches.

## Main definitions

* `TauCeti.PermutationNetwork X`: permutation networks on `X`, as lists of sets of switches.
* `TauCeti.PermutationNetwork.IsLayer`: the sets of pairwise disjoint switches.
* `TauCeti.PermutationNetwork.settings`: the subgroup of the settings of a set of switches.
* `TauCeti.PermutationNetwork.Realizes`: the permutations realised by a network.
* `TauCeti.PermutationNetwork.Rearrangeable`: the networks of layers realising every permutation.
* `TauCeti.PermutationNetwork.numSwitches`: the number of switches of a network.

## Main results

* `TauCeti.PermutationNetwork.mem_settings_iff`: the settings of a layer, point by point.
* `TauCeti.PermutationNetwork.existsUnique_mem_settings`: one setting for each set of switches.
* `TauCeti.PermutationNetwork.natCard_settings`: a layer with `k` switches has `2 ^ k` settings.
* `TauCeti.PermutationNetwork.Rearrangeable.clog_factorial_le_numSwitches`: the counting lower
  bound for the number of switches of a rearrangeable network.

## References

* N. Pippenger, *Rearrangeable Circuit-Switching Networks*, Technical Report 92-14, Department of
  Computer Science, University of British Columbia, 1992, Theorem 2.2, for the
  counting lower bound. Networks there are directed acyclic graphs and the count is of edges.
-/

public section

open Equiv
open scoped Pointwise

namespace TauCeti

/-- A permutation network on `X`: a list of finite sets of subsets of `X`. The subsets are meant to
be two-element sets, the switches, and the sets of switches to be layers; `Rearrangeable` requires
this through `IsLayer`. -/
abbrev PermutationNetwork (X : Type*) : Type _ := List (Finset (Finset X))

namespace PermutationNetwork

variable {X : Type*} {Λ : Finset (Finset X)}

/-- A layer: a finite set of pairwise disjoint switches, each a two-element set. -/
structure IsLayer (Λ : Finset (Finset X)) : Prop where
  /-- Every switch has two elements. -/
  card_eq_two : ∀ s ∈ Λ, s.card = 2
  /-- Different switches are disjoint. -/
  pairwiseDisjoint : (Λ : Set (Finset X)).PairwiseDisjoint id

theorem isLayer_empty : IsLayer (∅ : Finset (Finset X)) := ⟨by simp, by simp⟩

namespace IsLayer

theorem mono {Λ' : Finset (Finset X)} (hΛ : IsLayer Λ) (h : Λ' ⊆ Λ) : IsLayer Λ' :=
  ⟨fun s hs => hΛ.card_eq_two s (h hs), hΛ.pairwiseDisjoint.subset (by exact_mod_cast h)⟩

/-- Two switches of a layer with a common point are equal. -/
theorem eq_of_mem (hΛ : IsLayer Λ) {s t : Finset X} (hs : s ∈ Λ) (ht : t ∈ Λ) {x : X}
    (hxs : x ∈ s) (hxt : x ∈ t) : s = t :=
  Set.PairwiseDisjoint.elim_finset hΛ.pairwiseDisjoint hs ht x hxs hxt

/-- The partner of a point in a layer is unique: two switches `{a, b}` and `{a, c}` of a layer have
`b = c`. -/
theorem eq_of_pair_mem [DecidableEq X] (hΛ : IsLayer Λ) {a b c : X} (hb : {a, b} ∈ Λ)
    (hc : {a, c} ∈ Λ) : b = c := by
  have hcard := hΛ.card_eq_two _ hb
  have hmem : b ∈ ({a, c} : Finset X) :=
    hΛ.eq_of_mem hb hc (x := a) (by simp) (by simp) ▸ by simp
  obtain rfl | hba := eq_or_ne b a
  · simp at hcard
  · simpa [hba] using hmem

/-- A layer on a finite set with `m` points has at most `m / 2` switches. -/
theorem two_mul_card_le [Fintype X] (hΛ : IsLayer Λ) : 2 * Λ.card ≤ Fintype.card X := by
  classical
  calc 2 * Λ.card = ∑ s ∈ Λ, s.card := by
        rw [Finset.sum_congr rfl hΛ.card_eq_two, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = (Λ.biUnion id).card := (Finset.card_biUnion hΛ.pairwiseDisjoint).symm
    _ ≤ Fintype.card X := Finset.card_le_univ _

end IsLayer

section Settings

variable [DecidableEq X]

/-- The settings of a set `Λ` of switches: the subgroup of the permutations generated by the
transpositions of the switches of `Λ`. -/
def settings (Λ : Finset (Finset X)) : Subgroup (Perm X) :=
  Subgroup.closure {σ | ∃ u v, u ≠ v ∧ ({u, v} : Finset X) ∈ Λ ∧ σ = swap u v}

theorem swap_mem_settings {u v : X} (h : ({u, v} : Finset X) ∈ Λ) : swap u v ∈ settings Λ := by
  obtain rfl | huv := eq_or_ne u v
  · rw [swap_self]
    exact one_mem _
  · exact Subgroup.subset_closure ⟨u, v, huv, h, rfl⟩

theorem settings_mono {Λ' : Finset (Finset X)} (h : Λ' ⊆ Λ) : settings Λ' ≤ settings Λ :=
  Subgroup.closure_mono fun _ ⟨u, v, huv, hs, hσ⟩ => ⟨u, v, huv, h hs, hσ⟩

/-- A subgroup contains the settings of `Λ` as soon as it contains the transpositions of the
switches of `Λ`. -/
theorem settings_le {H : Subgroup (Perm X)} (h : ∀ u v, {u, v} ∈ Λ → swap u v ∈ H) :
    settings Λ ≤ H :=
  (Subgroup.closure_le H).mpr fun _ ⟨u, v, _, hs, hσ⟩ => hσ ▸ h u v hs

@[simp]
theorem settings_empty : settings (∅ : Finset (Finset X)) = ⊥ := by
  simp [settings]

/-- A setting of a layer moves every point inside its switch. -/
private theorem apply_eq_or_pair_mem_of_mem_settings (hΛ : IsLayer Λ) {σ : Perm X}
    (hσ : σ ∈ settings Λ) (x : X) : σ x = x ∨ {x, σ x} ∈ Λ := by
  induction hσ using Subgroup.closure_induction generalizing x with
  | mem σ h =>
    obtain ⟨u, v, -, huv, rfl⟩ := h
    obtain rfl | hxu := eq_or_ne x u
    · simp [huv]
    obtain rfl | hxv := eq_or_ne x v
    · simp [Finset.pair_comm x u, huv]
    · simp [swap_apply_of_ne_of_ne hxu hxv]
  | one => simp
  | mul σ τ _ _ hσ hτ =>
    rw [Perm.mul_apply]
    obtain h | h := hτ x
    · rw [h]
      exact hσ x
    obtain h' | h' := hσ (τ x)
    · rw [h']
      exact .inr h
    -- Both `x` and `σ (τ x)` are the partner of `τ x`.
    · exact .inl (hΛ.eq_of_pair_mem (Finset.pair_comm x (τ x) ▸ h) h').symm
  | inv σ _ hσ =>
    simpa [eq_comm, Finset.pair_comm] using hσ (σ⁻¹ x)

/-- A permutation that moves every point inside a switch of `Λ` is a setting of `Λ`. -/
theorem mem_settings_of_forall {σ : Perm X} (hσ : ∀ x, σ x = x ∨ {x, σ x} ∈ Λ) :
    σ ∈ settings Λ := by
  rw [settings, mem_closure_isSwap (by rintro _ ⟨u, v, huv, -, rfl⟩; exact ⟨u, v, huv, rfl⟩)]
  refine ⟨(Λ.biUnion id).finite_toSet.subset fun x hx => ?_, fun x => ?_⟩
  · have := (hσ x).resolve_left hx
    exact Finset.mem_biUnion.mpr ⟨_, this, by simp⟩
  · obtain h | h := hσ x
    · rw [h]
      exact MulAction.mem_orbit_self x
    · exact ⟨⟨swap x (σ x), swap_mem_settings h⟩, swap_apply_left x (σ x)⟩

/-- The settings of a layer are the permutations that move every point inside its switch: each
point is fixed, or it forms a switch with its image. -/
theorem mem_settings_iff (hΛ : IsLayer Λ) {σ : Perm X} :
    σ ∈ settings Λ ↔ ∀ x, σ x = x ∨ {x, σ x} ∈ Λ :=
  ⟨apply_eq_or_pair_mem_of_mem_settings hΛ, mem_settings_of_forall⟩

/-- A setting of a layer is an involution. -/
theorem mul_self_eq_one_of_mem_settings (hΛ : IsLayer Λ) {σ : Perm X} (hσ : σ ∈ settings Λ) :
    σ * σ = 1 := by
  ext x
  rw [Perm.mul_apply, Perm.one_apply]
  obtain h | h := (mem_settings_iff hΛ).mp hσ x
  · rw [h, h]
  obtain h' | h' := (mem_settings_iff hΛ).mp hσ (σ x)
  · rw [h', σ.injective h']
  · exact (hΛ.eq_of_pair_mem (Finset.pair_comm x (σ x) ▸ h) h').symm

/-- The settings of a layer commute. -/
theorem isMulCommutative_settings (hΛ : IsLayer Λ) : IsMulCommutative (settings Λ) :=
  .of_comm <| Commute.of_orderOf_dvd_two fun ρ => orderOf_dvd_of_pow_eq_one <|
    (sq ρ).trans (Subtype.ext (mul_self_eq_one_of_mem_settings hΛ ρ.property))

/-- Some setting of a layer sets all its switches. -/
private theorem exists_mem_settings_forall_ne_iff (hΛ : IsLayer Λ) :
    ∃ σ ∈ settings Λ, ∀ x, σ x ≠ x ↔ ∃ s ∈ Λ, x ∈ s := by
  induction Λ using Finset.induction_on with
  | empty => exact ⟨1, one_mem _, by simp⟩
  | insert s Λ hs ih =>
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (hΛ.card_eq_two s (Finset.mem_insert_self s Λ))
    obtain ⟨σ, hσ, hσx⟩ := ih (hΛ.mono (Finset.subset_insert _ Λ))
    have fixed {x : X} (hx : x ∈ ({u, v} : Finset X)) : σ x = x := by
      by_contra h
      obtain ⟨t, ht, hxt⟩ := (hσx x).mp h
      exact hs (hΛ.eq_of_mem (Finset.mem_insert_self _ Λ) (Finset.mem_insert_of_mem ht) hx hxt ▸ ht)
    have hu : σ u = u := fixed (by simp)
    have hv : σ v = v := fixed (by simp)
    refine ⟨swap u v * σ, mul_mem (swap_mem_settings (Finset.mem_insert_self _ Λ))
      (settings_mono (Finset.subset_insert _ Λ) hσ), fun x => ?_⟩
    obtain rfl | hxu := eq_or_ne x u
    · simp [hu, huv.symm]
    obtain rfl | hxv := eq_or_ne x v
    · simp [hv, huv]
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne (fun h => hxu (σ.injective (h.trans hu.symm)))
      (fun h => hxv (σ.injective (h.trans hv.symm))), hσx]
    simp [hxu, hxv]

/-- A setting of a layer is determined by the points it moves. -/
private theorem eq_of_mem_settings (hΛ : IsLayer Λ) {σ τ : Perm X} (hσ : σ ∈ settings Λ)
    (hτ : τ ∈ settings Λ) (h : ∀ x, σ x ≠ x ↔ τ x ≠ x) : σ = τ := by
  ext x
  by_cases hx : σ x = x
  · rw [hx, not_ne_iff.mp fun h' => (h x).mpr h' hx]
  · exact hΛ.eq_of_pair_mem (((mem_settings_iff hΛ).mp hσ x).resolve_left hx)
      (((mem_settings_iff hΛ).mp hτ x).resolve_left ((h x).mp hx))

/-- For every subset `Λ'` of a layer `Λ`, exactly one setting of `Λ` sets the switches of `Λ'` and
no other switch, that is, moves exactly the points of the switches of `Λ'`. -/
theorem existsUnique_mem_settings (hΛ : IsLayer Λ) {Λ' : Finset (Finset X)} (h : Λ' ⊆ Λ) :
    ∃! σ, σ ∈ settings Λ ∧ ∀ x, σ x ≠ x ↔ ∃ s ∈ Λ', x ∈ s := by
  obtain ⟨σ, hσ, hσx⟩ := exists_mem_settings_forall_ne_iff (hΛ.mono h)
  exact ⟨σ, ⟨settings_mono h hσ, hσx⟩, fun τ hτ =>
    eq_of_mem_settings hΛ hτ.1 (settings_mono h hσ) fun x => (hτ.2 x).trans (hσx x).symm⟩

/-- The points moved by a setting of a layer are the points of some of its switches. -/
private theorem exists_subset_forall_ne_iff (hΛ : IsLayer Λ) {σ : Perm X} (hσ : σ ∈ settings Λ) :
    ∃ Λ' ⊆ Λ, ∀ x, σ x ≠ x ↔ ∃ s ∈ Λ', x ∈ s := by
  classical
  refine ⟨{s ∈ Λ | ∃ y, σ y ≠ y ∧ {y, σ y} = s}, Finset.filter_subset _ _,
    fun x => ⟨fun hx => ?_, ?_⟩⟩
  · exact ⟨{x, σ x}, Finset.mem_filter.mpr
      ⟨((mem_settings_iff hΛ).mp hσ x).resolve_left hx, x, hx, rfl⟩, by simp⟩
  · rintro ⟨s, hs, hxs⟩ hx
    obtain ⟨-, y, hy, rfl⟩ := Finset.mem_filter.mp hs
    obtain rfl | rfl : x = y ∨ x = σ y := by simpa using hxs
    · exact hy hx
    · exact hy (σ.injective hx)

/-- A layer with `k` switches has `2 ^ k` settings. -/
theorem natCard_settings (hΛ : IsLayer Λ) : Nat.card (settings Λ) = 2 ^ Λ.card := by
  choose f hf _ using fun Λ' : Λ.powerset =>
    existsUnique_mem_settings hΛ (Finset.mem_powerset.mp Λ'.property)
  have hbij : Function.Bijective fun Λ' => (⟨f Λ', (hf Λ').1⟩ : settings Λ) := by
    constructor
    · have hle {Λ₁ Λ₂ : Λ.powerset} (h : f Λ₁ = f Λ₂) : Λ₁.val ⊆ Λ₂.val := fun s hs => by
        have hsΛ := Finset.mem_powerset.mp Λ₁.property hs
        obtain ⟨x, hx⟩ := Finset.card_pos.mp ((hΛ.card_eq_two s hsΛ).symm ▸ two_pos)
        obtain ⟨t, ht, hxt⟩ := ((hf Λ₂).2 x).mp (h ▸ ((hf Λ₁).2 x).mpr ⟨s, hs, hx⟩)
        exact hΛ.eq_of_mem hsΛ (Finset.mem_powerset.mp Λ₂.property ht) hx hxt ▸ ht
      intro Λ₁ Λ₂ h
      have h := congrArg Subtype.val h
      exact Subtype.ext ((hle h).antisymm (hle h.symm))
    · rintro ⟨σ, hσ⟩
      obtain ⟨Λ', hΛ', h⟩ := exists_subset_forall_ne_iff hΛ hσ
      exact ⟨⟨Λ', Finset.mem_powerset.mpr hΛ'⟩, Subtype.ext <| eq_of_mem_settings hΛ (hf _).1 hσ
        fun x => ((hf _).2 x).trans (h x).symm⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_eq_fintype_card, Fintype.card_coe,
    Finset.card_powerset]

end Settings

section Realizes

variable [DecidableEq X] {N : PermutationNetwork X} {π : Perm X}

/-- A network `[Λ₁, …, Λ_L]` realises the products `g₁ * ⋯ * g_L` in which each `gᵢ` is a setting
of `Λᵢ`. As permutations are multiplied as functions, the last layer acts first. -/
def Realizes (N : PermutationNetwork X) (π : Perm X) : Prop :=
  ∃ gs : List (Perm X), List.Forall₂ (fun Λ g => g ∈ settings Λ) N gs ∧ gs.prod = π

@[simp]
theorem realizes_nil_iff : Realizes ([] : PermutationNetwork X) π ↔ π = 1 := by
  simp [Realizes, eq_comm]

theorem realizes_cons_iff :
    Realizes (Λ :: N) π ↔ ∃ g ∈ settings Λ, ∃ σ, N.Realizes σ ∧ g * σ = π := by
  constructor
  · rintro ⟨_, h, rfl⟩
    obtain ⟨g, gs, hg, hgs, rfl⟩ := List.forall₂_cons_left_iff.mp h
    exact ⟨g, hg, gs.prod, ⟨gs, hgs, rfl⟩, by simp⟩
  · rintro ⟨g, hg, _, ⟨gs, hgs, rfl⟩, rfl⟩
    exact ⟨g :: gs, .cons hg hgs, by simp⟩

@[simp]
theorem realizes_singleton_iff : Realizes [Λ] π ↔ π ∈ settings Λ := by
  simp [realizes_cons_iff]

theorem realizes_append_iff {M : PermutationNetwork X} :
    Realizes (M ++ N) π ↔ ∃ σ, M.Realizes σ ∧ ∃ τ, N.Realizes τ ∧ σ * τ = π := by
  induction M generalizing π with
  | nil => simp
  | cons Λ M ih =>
    simp only [List.cons_append, realizes_cons_iff, ih]
    constructor
    · rintro ⟨g, hg, _, ⟨σ, hσ, τ, hτ, rfl⟩, rfl⟩
      exact ⟨g * σ, ⟨g, hg, σ, hσ, rfl⟩, τ, hτ, mul_assoc g σ τ⟩
    · rintro ⟨_, ⟨g, hg, σ, hσ, rfl⟩, τ, hτ, rfl⟩
      exact ⟨g, hg, σ * τ, ⟨σ, hσ, τ, hτ, rfl⟩, (mul_assoc g σ τ).symm⟩

/-- Realisation by a network whose layers are given as a family indexed by `Fin L`. -/
theorem realizes_ofFn_iff {L : ℕ} {Λ : Fin L → Finset (Finset X)} :
    Realizes (List.ofFn Λ) π ↔
      ∃ g : Fin L → Perm X, (∀ i, g i ∈ settings (Λ i)) ∧ (List.ofFn g).prod = π := by
  induction L generalizing π with
  | zero => simp [eq_comm]
  | succ L ih =>
    simp only [List.ofFn_succ, realizes_cons_iff, ih, Fin.exists_fin_succ_pi, Fin.forall_fin_succ,
      Fin.cons_zero, Fin.cons_succ, List.prod_cons]
    constructor
    · rintro ⟨g, hg, _, ⟨gs, hgs, rfl⟩, rfl⟩
      exact ⟨g, gs, ⟨hg, hgs⟩, rfl⟩
    · rintro ⟨g, gs, ⟨hg, hgs⟩, rfl⟩
      exact ⟨g, hg, _, ⟨gs, hgs, rfl⟩, rfl⟩

/-- A subgroup that contains the settings of every layer contains the permutations that the network
realises. -/
theorem Realizes.mem_of_settings_le {H : Subgroup (Perm X)} (h : N.Realizes π)
    (hN : ∀ Λ ∈ N, settings Λ ≤ H) : π ∈ H := by
  induction N generalizing π with
  | nil => exact realizes_nil_iff.mp h ▸ one_mem H
  | cons Λ N ih =>
    obtain ⟨g, hg, σ, hσ, rfl⟩ := realizes_cons_iff.mp h
    exact mul_mem (hN Λ (by simp) hg) (ih hσ fun Λ' h => hN Λ' (List.mem_cons_of_mem Λ h))

/-- A network is rearrangeable when its entries are layers and it realises every permutation. -/
structure Rearrangeable (N : PermutationNetwork X) : Prop where
  /-- The entries of the network are layers. -/
  isLayer : ∀ Λ ∈ N, IsLayer Λ
  /-- Every permutation is realised. -/
  realizes : ∀ π : Perm X, N.Realizes π

end Realizes

/-- The number of switches of a network. -/
def numSwitches (N : PermutationNetwork X) : ℕ := (N.map Finset.card).sum

@[simp]
theorem numSwitches_nil : numSwitches ([] : PermutationNetwork X) = 0 := (rfl)

@[simp]
theorem numSwitches_cons (Λ : Finset (Finset X)) (N : PermutationNetwork X) :
    numSwitches (Λ :: N) = Λ.card + N.numSwitches := by
  simp [numSwitches]

@[simp]
theorem numSwitches_append (M N : PermutationNetwork X) :
    numSwitches (M ++ N) = M.numSwitches + N.numSwitches := by
  simp [numSwitches]

/-- A network with `s` switches realises at most `2 ^ s` permutations. -/
theorem natCard_setOf_realizes_le [DecidableEq X] {N : PermutationNetwork X}
    (hN : ∀ Λ ∈ N, IsLayer Λ) : Nat.card {π | N.Realizes π} ≤ 2 ^ N.numSwitches := by
  induction N with
  | nil => simp
  | cons Λ N ih =>
    have heq : {π | Realizes (Λ :: N) π} = (settings Λ : Set (Perm X)) * {σ | Realizes N σ} := by
      ext π
      simp [realizes_cons_iff, Set.mem_mul]
    rw [heq, numSwitches_cons, pow_add, ← natCard_settings (hN Λ (by simp))]
    exact Set.natCard_mul_le.trans
      (Nat.mul_le_mul_left _ (ih fun Λ' h => hN Λ' (List.mem_cons_of_mem Λ h)))

/-- **The counting lower bound.** A rearrangeable network on a finite set `X` has at least
`⌈log₂ |X|!⌉` switches. -/
theorem Rearrangeable.clog_factorial_le_numSwitches [Fintype X] [DecidableEq X]
    {N : PermutationNetwork X} (hN : N.Rearrangeable) :
    Nat.clog 2 (Fintype.card X).factorial ≤ N.numSwitches := by
  refine Nat.clog_le_of_le_pow (le_trans (le_of_eq ?_) (natCard_setOf_realizes_le hN.isLayer))
  rw [Set.eq_univ_of_forall (s := {π | N.Realizes π}) hN.realizes, Nat.card_univ, Nat.card_perm,
    Nat.card_eq_fintype_card]

end PermutationNetwork

end TauCeti
