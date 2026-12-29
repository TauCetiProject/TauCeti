/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.PartialSups
import Mathlib.Data.Finset.Card

/-!
# Partial suprema

This file has three groups of results on Mathlib's `partialSups`.

* For a sequence `S : ℕ → α` in a join-semilattice, the partial supremum of `S` up to time `t + k`
  is the join of the one up to time `t` and of the one up to time `k` of the sequence restarted at
  `t`. If `S t` is at least all the earlier values, only the restarted sequence matters.
* A monotone map from a linear order to a join-semilattice commutes with `partialSups`.
* The running maximum `partialSups w` of an injective map `w` from a linear order to itself, for
  instance of a permutation of `Fin n` or of a sequence of distinct natural numbers, lies above the
  identity.

## Main results

* `TauCeti.partialSups_add` and `TauCeti.partialSups_add_of_forall_lt_le`: the partial suprema of a
  sequence restarted at a later time.
* `Monotone.map_partialSups`: a monotone map on a linear order commutes with `partialSups`.
* `Function.Injective.le_partialSups_apply`: `i ≤ partialSups w i` for an injective map `w`.

## References

* The argument for injective maps is that of `EnumerativeCombinatorics.le_prefixMax`, for
  permutations of `Fin n`, in the file
  `EnumerativeCombinatorics/Permutation/PatternAvoidance.lean` of the Lean library
  <https://github.com/AxiomMath/EnumerativeCombinatorics> (Colin Defant, Apache-2.0, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa).
-/

public section

namespace TauCeti

variable {α : Type*} [SemilatticeSup α]

/-- The partial supremum up to time `t + k` is the join of the partial supremum up to time `t` and
of the partial supremum up to time `k` of the sequence restarted at time `t`. -/
theorem partialSups_add (S : ℕ → α) (t k : ℕ) :
    partialSups S (t + k) = partialSups S t ⊔ partialSups (fun i ↦ S (t + i)) k := by
  refine le_antisymm (partialSups_le _ _ _ fun j hj ↦ ?_)
    (sup_le ((partialSups S).monotone (Nat.le_add_right t k))
      (partialSups_le _ _ _ fun i hi ↦ le_partialSups_of_le S (Nat.add_le_add_left hi t)))
  rcases le_total j t with hjt | hjt
  · exact (le_partialSups_of_le S hjt).trans le_sup_left
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hjt
    exact (le_partialSups_of_le (fun i ↦ S (t + i)) (Nat.le_of_add_le_add_left hj)).trans
      le_sup_right

/-- If `S t` is at least all the earlier values of `S`, the partial supremum up to time `t + k` is
the partial supremum up to time `k` of the sequence restarted at time `t`. -/
theorem partialSups_add_of_forall_lt_le {S : ℕ → α} {t : ℕ} (h : ∀ j < t, S j ≤ S t) (k : ℕ) :
    partialSups S (t + k) = partialSups (fun i ↦ S (t + i)) k := by
  rw [partialSups_add, sup_eq_right]
  refine partialSups_le _ _ _ fun j hj ↦ ?_
  refine le_trans ?_ (le_partialSups_of_le (fun i ↦ S (t + i)) k.zero_le)
  rcases hj.lt_or_eq with hlt | rfl
  exacts [h j hlt, le_rfl]

end TauCeti

/-- A monotone map from a linear order to a join-semilattice commutes with partial suprema. This is
Mathlib's `map_partialSups`, read from right to left, for a function which is not bundled as a join
homomorphism. -/
theorem Monotone.map_partialSups {ι α β : Type*} [Preorder ι] [LocallyFiniteOrderBot ι]
    [LinearOrder α] [SemilatticeSup β] {f : α → β} (hf : Monotone f) (g : ι → α) (i : ι) :
    f (partialSups g i) = partialSups (fun j ↦ f (g j)) i :=
  (_root_.map_partialSups (⟨f, hf.map_sup⟩ : SupHom α β) g i).symm

open Finset

/-- The running maximum of an injective map from a linear order to itself is at least `i` at
position `i`. -/
theorem Function.Injective.le_partialSups_apply {ι : Type*} [LinearOrder ι]
    [LocallyFiniteOrderBot ι] {w : ι → ι} (hw : Function.Injective w) (i : ι) :
    i ≤ partialSups w i := by
  by_contra! h
  exact (card_lt_card (Iic_ssubset_Iic.2 h)).not_ge (card_le_card_of_injOn w
    (fun j hj => by simpa using le_partialSups_of_le w (mem_Iic.1 hj)) hw.injOn)
