/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GameTheory.Cooperative.MarginalVector
import TauCeti.Data.Fintype.Fiber
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Counting player orders with prescribed predecessors

For a coalition `S` not containing a player `i`, exactly
`S.card! * (Fintype.card ι - 1 - S.card)!` orders have `S` as the predecessors of `i`.
This multiplicity converts uniform averages of marginal vectors into coalition sums.
The proof counts equivalences preserving the three blocks before, at, and after the player.
It uses `Nat.card_subtype_equiv_of_map_univ_eq` to count these block-preserving equivalences.

The counting convention follows L. S. Shapley, *A value for n-person games*, RAND P-295
(1952), Section 6, and the coefficients in formulas (12)–(13).
See also L. S. Shapley, *Notes on n-person games VII: cores of convex games*,
RAND RM-4571-PR (1965), Section 2.3, formulas (9)–(10), for the order and marginal-vector
convention.
-/

public section

namespace TauCeti

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def playerBlock (S : Finset ι) (i j : ι) : Fin 3 :=
  if j ∈ S then 0 else if j = i then 1 else 2

private def positionBlock (s : ℕ) (j : Fin (Fintype.card ι)) : Fin 3 :=
  if j.val < s then 0 else if j.val = s then 1 else 2

private lemma count_playerBlock (S : Finset ι) {i : ι} (hi : i ∉ S) (c : Fin 3) :
    Function.occCount (playerBlock S i) c =
      (if c = 0 then S.card else if c = 1 then 1 else Fintype.card ι - 1 - S.card) := by
  have hzero : Function.occCount (playerBlock S i) 0 = S.card := by
    rw [Function.occCount_eq_card_filter]
    have h : (univ.filter fun j ↦ playerBlock S i j = 0) = S := by
      ext j
      by_cases hj : j ∈ S <;> by_cases hji : j = i <;> simp [playerBlock, hj, hji]
    rw [h]
  have hone : Function.occCount (playerBlock S i) 1 = 1 := by
    rw [Function.occCount_eq_card_filter]
    have h : ((univ : Finset ι).filter fun j ↦ playerBlock S i j = 1) = {i} := by
      apply Finset.ext
      intro j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      unfold playerBlock
      split_ifs <;> grind
    simp [h]
  have hsum := Function.sum_occCount_eq_card (playerBlock S i)
    (T := univ) (fun _ ↦ mem_univ _)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero,
    add_zero, Nat.card_eq_fintype_card] at hsum
  fin_cases c <;> grind

omit [DecidableEq ι] in
private lemma count_positionBlock {S : Finset ι} {i : ι} (hi : i ∉ S) (c : Fin 3) :
    Function.occCount (positionBlock (ι := ι) S.card) c =
      (if c = 0 then S.card else if c = 1 then 1 else Fintype.card ι - 1 - S.card) := by
  classical
  have hlt := Finset.card_lt_univ_of_notMem hi
  have hzero : Function.occCount (positionBlock (ι := ι) S.card) 0 = S.card := by
    rw [Function.occCount_eq_card_filter]
    have h : (univ.filter fun j ↦ positionBlock (ι := ι) S.card j = 0) =
        (univ.filter fun j : Fin (Fintype.card ι) ↦ j.val < S.card) := by
      ext j
      by_cases hj : j.val < S.card <;> by_cases hje : j.val = S.card <;>
        simp [positionBlock, hj, hje]
    rw [h, Fin.card_filter_val_lt, min_eq_right hlt.le]
  have hone : Function.occCount (positionBlock (ι := ι) S.card) 1 = 1 := by
    rw [Function.occCount_eq_card_filter]
    have h : (univ.filter fun j ↦ positionBlock (ι := ι) S.card j = 1) =
        {⟨S.card, hlt⟩} := by
      apply Finset.ext
      intro j
      simp only [mem_filter, mem_univ, true_and, mem_singleton, positionBlock,
        Fin.ext_iff]
      split_ifs <;> omega
    simp [h]
  have hsum := Function.sum_occCount_eq_card (positionBlock (ι := ι) S.card)
    (T := univ) (fun _ ↦ mem_univ _)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero,
    add_zero, Nat.card_eq_fintype_card, Fintype.card_fin] at hsum
  fin_cases c <;> grind

private lemma predecessors_eq_iff_blocks (S : Finset ι) {i : ι} (hi : i ∉ S)
    (σ : ι ≃ Fin (Fintype.card ι)) :
    predecessors σ i = S ↔ ∀ j, positionBlock S.card (σ j) = playerBlock S i j := by
  constructor
  · intro h
    have hpos : (σ i).val = S.card := by rw [← card_predecessors, h]
    have hmem (j : ι) : j ∈ S ↔ (σ j).val < S.card := by
      simpa only [h, Fin.lt_def, hpos] using mem_predecessors σ i j
    intro j
    have heq : (σ j).val = S.card ↔ j = i := by
      rw [← hpos, ← Fin.ext_iff, σ.injective.eq_iff]
    simp [positionBlock, playerBlock, hmem, heq]
  · intro h
    have hpos : (σ i).val = S.card := by
      have := h i
      simp only [playerBlock, ite_eq_right hi, ↓reduceIte] at this
      unfold positionBlock at this
      split_ifs at this <;> simp_all
    ext j
    have := h j
    simp only [mem_predecessors, Fin.lt_def, hpos]
    unfold positionBlock playerBlock at this
    split_ifs at this <;> simp_all

end TauCeti

namespace Finset

open TauCeti

variable {ι : Type*} [Fintype ι]

/-- The number of orders with a prescribed predecessor coalition. Both the order within
that coalition and the order after the player can be chosen freely. -/
theorem card_orders_predecessors (S : Finset ι) {i : ι} (hi : i ∉ S) :
    Nat.card {σ : ι ≃ Fin (Fintype.card ι) // predecessors σ i = S} =
      S.card.factorial * (Fintype.card ι - 1 - S.card).factorial := by
  classical
  let u := playerBlock S i
  let v := positionBlock (ι := ι) S.card
  have huv : univ.val.map u = univ.val.map v := by
    apply Multiset.ext.mpr
    intro c
    rw [← Function.occCount_eq_count_map_univ, ← Function.occCount_eq_count_map_univ]
    exact (count_playerBlock S hi c).trans (count_positionBlock hi c).symm
  have hcount := Nat.card_subtype_equiv_of_map_univ_eq (u := u) (v := v) rfl huv.symm
  have hprod : ∏ c ∈ (univ.val.map u).toFinset,
      Nat.factorial ((univ.val.map u).count c) =
      ∏ c : Fin 3, Nat.factorial ((univ.val.map u).count c) := by
    apply prod_subset (subset_univ _)
    intro c _ hc
    rw [Multiset.count_eq_zero_of_notMem (by simpa using hc), Nat.factorial_zero]
  rw [hprod] at hcount
  dsimp only [u] at hcount
  simp_rw [← Function.occCount_eq_count_map_univ, count_playerBlock S hi] at hcount
  rw [Nat.card_congr (Equiv.subtypeEquivRight (predecessors_eq_iff_blocks S hi))]
  simpa [u, v, Fin.prod_univ_succ] using hcount

end Finset
