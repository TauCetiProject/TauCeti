/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.PermutationNetwork.Basic
public import TauCeti.GroupTheory.Perm.FiberSubgroup
import Mathlib.Data.Finset.Powerset
import Mathlib.GroupTheory.Perm.ClosureSwap

/-!
# Permutation networks and the fibres of a map

Two constructions of layers from a map, used to build networks recursively.

* For a map `f` on a finite set `X`, `TauCeti.PermutationNetwork.fiberLayer f` is the set of all
  switches inside the fibres of `f`. Its settings are all the permutations that keep every fibre of
  `f` (`TauCeti.PermutationNetwork.settings_fiberLayer`), and it is a layer when the fibres have at
  most two points. For the first projection of `Y × ZMod 2` these permutations are the toggles of
  `TauCeti.toggle`.
* Given a map `κ` on `X` and a set of switches on each fibre of `κ`,
  `TauCeti.PermutationNetwork.fiberUnion` is their union, a set of switches on `X`. Networks of the
  same depth on the fibres of `κ` are run side by side by taking the union layer by layer. The
  result realises exactly the permutations that keep every fibre of `κ` and restrict on each of them
  to a permutation realised there (`TauCeti.PermutationNetwork.realises_ofFn_fiberUnion_iff`).
-/

public section

open Equiv

namespace TauCeti

namespace PermutationNetwork

variable {X B : Type*}

section FiberLayer

variable [Fintype X] [DecidableEq B] {f : X → B}

/-- The set of all switches whose two points lie in one fibre of `f`. It is a layer when the fibres
of `f` have at most two points. -/
def fiberLayer (f : X → B) : Finset (Finset X) :=
  {s ∈ Finset.univ.powersetCard 2 | ∀ x ∈ s, ∀ y ∈ s, f x = f y}

@[simp]
theorem mem_fiberLayer_iff {s : Finset X} :
    s ∈ fiberLayer f ↔ s.card = 2 ∧ ∀ x ∈ s, ∀ y ∈ s, f x = f y := by
  simp [fiberLayer]

theorem pair_mem_fiberLayer_iff [DecidableEq X] {x y : X} :
    {x, y} ∈ fiberLayer f ↔ x ≠ y ∧ f x = f y := by
  obtain rfl | hxy := eq_or_ne x y
  · simp
  · rw [mem_fiberLayer_iff, Finset.card_pair hxy]
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    grind

theorem isLayer_fiberLayer (hf : ∀ b, Finset.card {x | f x = b} ≤ 2) :
    IsLayer (fiberLayer f) where
  card_eq_two _ hs := (mem_fiberLayer_iff.mp hs).1
  pairwiseDisjoint s hs t ht hst := by
    refine Finset.disjoint_left.mpr fun x hxs hxt => hst ?_
    -- A switch through `x` is the whole fibre of `f x`.
    have key {s : Finset X} (hs : s ∈ fiberLayer f) (hx : x ∈ s) :
        s = ({y | f y = f x} : Finset X) := by
      obtain ⟨hcard, h⟩ := mem_fiberLayer_iff.mp hs
      exact Finset.eq_of_subset_of_card_le (fun y hy => by simpa using h y hy x hx)
        ((hf (f x)).trans hcard.ge)
    exact (key hs hxs).trans (key ht hxt).symm

/-- The switches inside the fibres of `f` generate the group of the permutations that keep every
fibre of `f`. -/
theorem settings_fiberLayer [DecidableEq X] (f : X → B) :
    settings (fiberLayer f) = fiberSubgroup f := by
  refine le_antisymm (settings_le fun u v h =>
    swap_mem_fiberSubgroup (pair_mem_fiberLayer_iff.mp h).2) fun σ hσ => ?_
  refine mem_settings_of_forall fun x => or_iff_not_imp_left.mpr fun hx => ?_
  exact pair_mem_fiberLayer_iff.mpr ⟨Ne.symm hx, (mem_fiberSubgroup.mp hσ x).symm⟩

end FiberLayer

section FiberUnion

variable [Fintype B] [DecidableEq X] {κ : X → B}

/-- The union of sets of switches given on each fibre of `κ`, as a set of switches of `X`. -/
def fiberUnion (κ : X → B) (Λ : ∀ b, Finset (Finset {x // κ x = b})) : Finset (Finset X) :=
  Finset.univ.biUnion fun b => (Λ b).map (Finset.mapEmbedding (.subtype _)).toEmbedding

theorem mem_fiberUnion_iff {Λ : ∀ b, Finset (Finset {x // κ x = b})} {s : Finset X} :
    s ∈ fiberUnion κ Λ ↔ ∃ b, ∃ t ∈ Λ b, t.map (.subtype _) = s := by
  simp [fiberUnion]

/-- Two points form a switch of a union over the fibres of `κ` if and only if they lie in one fibre
of `κ` and form a switch there. -/
theorem pair_mem_fiberUnion_iff {Λ : ∀ b, Finset (Finset {x // κ x = b})} {x y : X} :
    {x, y} ∈ fiberUnion κ Λ ↔ ∃ h : κ y = κ x, {⟨x, rfl⟩, ⟨y, h⟩} ∈ Λ (κ x) := by
  rw [mem_fiberUnion_iff]
  constructor
  · rintro ⟨b, t, ht, h⟩
    obtain ⟨hx, -⟩ : ∃ hx : κ x = b, (⟨x, hx⟩ : {x // κ x = b}) ∈ t := by
      simpa using (h ▸ by simp : x ∈ t.map (.subtype _))
    obtain ⟨hy, -⟩ : ∃ hy : κ y = b, (⟨y, hy⟩ : {x // κ x = b}) ∈ t := by
      simpa using (h ▸ by simp : y ∈ t.map (.subtype _))
    subst hx
    refine ⟨hy, ?_⟩
    convert ht
    exact Finset.map_injective (.subtype _) (by simp [h])
  · rintro ⟨h, hs⟩
    exact ⟨κ x, _, hs, by simp⟩

theorem isLayer_fiberUnion {Λ : ∀ b, Finset (Finset {x // κ x = b})} (hΛ : ∀ b, IsLayer (Λ b)) :
    IsLayer (fiberUnion κ Λ) where
  card_eq_two s hs := by
    obtain ⟨b, t, ht, rfl⟩ := mem_fiberUnion_iff.mp hs
    rw [Finset.card_map, (hΛ b).card_eq_two t ht]
  pairwiseDisjoint s hs s' hs' hne := by
    obtain ⟨b, t, ht, rfl⟩ := mem_fiberUnion_iff.mp hs
    obtain ⟨b', t', ht', rfl⟩ := mem_fiberUnion_iff.mp hs'
    refine Finset.disjoint_left.mpr fun x hx hx' => hne ?_
    obtain ⟨⟨x, rfl⟩, hxt, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨⟨y, rfl⟩, hyt, hxy⟩ := Finset.mem_map.mp hx'
    obtain rfl : y = x := hxy
    rw [(hΛ (κ y)).eq_of_mem ht ht' hxt hyt]

/-- The settings of a union of layers over the fibres of `κ` are the permutations that keep every
fibre of `κ` and restrict to a setting on each of them. -/
theorem mem_settings_fiberUnion_iff {Λ : ∀ b, Finset (Finset {x // κ x = b})}
    (hΛ : ∀ b, IsLayer (Λ b)) {σ : Perm X} :
    σ ∈ settings (fiberUnion κ Λ) ↔
      ∃ h : σ ∈ fiberSubgroup κ, ∀ b, fiberSubgroupMulEquivPiPerm κ ⟨σ, h⟩ b ∈ settings (Λ b) := by
  rw [mem_settings_iff (isLayer_fiberUnion hΛ)]
  simp only [mem_settings_iff (hΛ _), pair_mem_fiberUnion_iff]
  have hE (h : σ ∈ fiberSubgroup κ) (x : X) : fiberSubgroupMulEquivPiPerm κ ⟨σ, h⟩ (κ x) ⟨x, rfl⟩ =
      ⟨σ x, mem_fiberSubgroup.mp h x⟩ := Subtype.ext (by simp)
  constructor
  · intro h
    refine ⟨mem_fiberSubgroup.mpr fun x => (h x).elim (congrArg κ) Exists.fst, ?_⟩
    rintro _ ⟨x, rfl⟩
    rw [hE]
    exact (h x).imp Subtype.ext Exists.snd
  · rintro ⟨hσ, h⟩ x
    have hx := h (κ x) ⟨x, rfl⟩
    rw [hE] at hx
    exact hx.imp (congrArg Subtype.val) (Exists.intro _)

/-- A layerwise union over the fibres of `κ` of networks of the same depth realises exactly the
permutations that keep every fibre of `κ` and restrict, on each of them, to a permutation realised
by the network there. -/
theorem realises_ofFn_fiberUnion_iff {L : ℕ} {Λ : ∀ b, Fin L → Finset (Finset {x // κ x = b})}
    (hΛ : ∀ b i, IsLayer (Λ b i)) {π : Perm X} :
    Realises (List.ofFn fun i => fiberUnion κ fun b => Λ b i) π ↔
      ∃ h : π ∈ fiberSubgroup κ, ∀ b,
        Realises (List.ofFn (Λ b)) (fiberSubgroupMulEquivPiPerm κ ⟨π, h⟩ b) := by
  let E := fiberSubgroupMulEquivPiPerm κ
  have hU {i : Fin L} {σ : Perm X} := mem_settings_fiberUnion_iff (hΛ · i) (σ := σ)
  -- Products of families of permutations of the fibres are taken fibre by fibre.
  have hE (G : Fin L → fiberSubgroup κ) (b : B) :
      E (List.ofFn G).prod b = (List.ofFn fun i => E (G i) b).prod := by
    simpa [List.map_ofFn, Function.comp_def] using
      map_list_prod ((Pi.evalMonoidHom _ b).comp E.toMonoidHom) (List.ofFn G)
  have hval (G : Fin L → fiberSubgroup κ) :
      ((List.ofFn G).prod : Perm X) = (List.ofFn fun i => (G i : Perm X)).prod := by
    simp [List.map_ofFn, Function.comp_def]
  constructor
  · intro h
    obtain ⟨g, hg, rfl⟩ := realises_ofFn_iff.mp h
    choose hgκ hg using fun i => hU.mp (hg i)
    let G (i : Fin L) : fiberSubgroup κ := ⟨g i, hgκ i⟩
    have hG : ((List.ofFn G).prod : Perm X) = (List.ofFn g).prod := hval G
    refine ⟨hG ▸ Subtype.property _, fun b => realises_ofFn_iff.mpr
      ⟨fun i => E (G i) b, fun i => hg i b, ?_⟩⟩
    rw [← hE]
    exact congrArg (E · b) (Subtype.ext hG)
  · rintro ⟨hπ, h⟩
    choose g hg hprod using fun b => realises_ofFn_iff.mp (h b)
    refine realises_ofFn_iff.mpr ⟨fun i => E.symm fun b => g b i,
      fun i => hU.mpr ⟨Subtype.property _, fun b => ?_⟩, ?_⟩
    · simpa [E] using hg b i
    · have : (List.ofFn fun i => E.symm fun b => g b i).prod = ⟨π, hπ⟩ := by
        refine E.injective (funext fun b => ?_)
        rw [hE]
        simpa using hprod b
      rw [← hval, this]

end FiberUnion

end PermutationNetwork

end TauCeti
