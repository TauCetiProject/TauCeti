/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Order.Antichain
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sets
import TauCeti.Data.Finset.Option
import TauCeti.Order.UpperLower

/-!
# Dedekind numbers

The `n`-th Dedekind number `dedekind n` is the number of monotone Boolean functions of `n`
variables, that is, of monotone maps `Finset (Fin n) → Bool` where `false < true`. A monotone map
is determined by the up-closed family of subsets on which it is `true`, and that family by its
antichain of minimal members, so `dedekind n` also counts the up-closed families of subsets of an
`n`-element set and the antichains of such subsets.

Splitting the subsets of `Fin (n + 1)` according to whether they contain the new element shows
that a monotone Boolean function of `n + 1` variables is a pair `g ≤ h` of monotone Boolean
functions of `n` variables. The first values `2, 3, 6, 20, 168` are computed by evaluation, the
last of them through this recursion.

## Main definitions

* `TauCeti.dedekind`: the `n`-th Dedekind number.

## Main results

* `TauCeti.dedekind_card`: the Dedekind number `dedekind (Fintype.card α)` counts the monotone
  Boolean functions on the subsets of any finite type `α`.
* `TauCeti.dedekind_eq_card_upperSet`: `dedekind n` counts the up-closed families of subsets of
  `Fin n`.
* `TauCeti.dedekind_eq_card_isAntichain`: `dedekind n` counts the antichains of subsets of
  `Fin n`.
* `TauCeti.dedekind_succ`: `dedekind (n + 1)` counts the pairs `g ≤ h` of monotone Boolean
  functions of `n` variables.
* `TauCeti.dedekind_zero`, …, `TauCeti.dedekind_four`: the values `2, 3, 6, 20, 168`.

## References

* R. Dedekind, *Über Zerlegungen von Zahlen durch ihre größten gemeinsamen Teiler*, Festschrift
  Hoch. Braunschweig u. ges. Werke II (1897), 103–148.
* formal-conjectures, `FormalConjectures/Wikipedia/DedekindNumber.lean`, for the definitions of
  Dedekind numbers as counts of monotone Boolean functions and of antichains.
-/

public section

open Finset

namespace TauCeti

/-- The `n`-th *Dedekind number*: the number of monotone Boolean functions of `n` variables, that
is, of monotone maps `Finset (Fin n) → Bool` where `false < true`. -/
noncomputable def dedekind (n : ℕ) : ℕ :=
  Nat.card {f : Finset (Fin n) → Bool // Monotone f}

/-- The Dedekind number `dedekind (Fintype.card α)` counts the monotone Boolean functions on the
subsets of any finite type `α`. -/
theorem dedekind_card (α : Type*) [Fintype α] :
    dedekind (Fintype.card α) = Nat.card {f : Finset α → Bool // Monotone f} := by
  -- Relabel the subsets along `α ≃ Fin (Fintype.card α)`; this preserves inclusion both ways.
  let e := Fintype.equivFin α
  refine (Nat.card_congr (Equiv.subtypeEquiv (e.finsetCongr.arrowCongr (.refl Bool))
    fun f ↦ ⟨fun hf s t hst ↦ ?_, fun hf s t hst ↦ ?_⟩)).symm
  · simpa [Equiv.finsetCongr_symm, Equiv.finsetCongr_apply] using hf (map_subset_map.2 hst)
  · simpa [Equiv.finsetCongr_symm, Equiv.finsetCongr_apply, map_map] using
      hf (map_subset_map.2 hst : s.map e.toEmbedding ⊆ t.map e.toEmbedding)

/-- The Dedekind number `dedekind n` counts the up-closed families of subsets of `Fin n`. -/
theorem dedekind_eq_card_upperSet (n : ℕ) :
    dedekind n = Nat.card (UpperSet (Finset (Fin n))) :=
  Nat.card_congr UpperSet.equivMonotoneBool.symm

/-- The Dedekind number `dedekind n` counts the antichains of subsets of `Fin n`. -/
theorem dedekind_eq_card_isAntichain (n : ℕ) :
    dedekind n = Nat.card
      {𝒜 : Finset (Finset (Fin n)) // IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin n)))} := by
  rw [dedekind_eq_card_upperSet]
  exact Nat.card_congr <| UpperSet.equivAntichain.trans
    (Equiv.subtypeEquiv Fintype.finsetEquivSet fun _ ↦ Iff.rfl).symm

/-- **Recursion for Dedekind numbers.** `dedekind (n + 1)` counts the pairs `g ≤ h` of monotone
Boolean functions of `n` variables: a monotone Boolean function of `n + 1` variables is `g` on the
subsets not containing the new variable and `h` on those containing it. -/
theorem dedekind_succ (n : ℕ) :
    dedekind (n + 1) = Nat.card {p : {g : Finset (Fin n) → Bool // Monotone g} ×
      {g : Finset (Fin n) → Bool // Monotone g} // p.1 ≤ p.2} := by
  simpa using (dedekind_card (Option (Fin n))).trans (Nat.card_congr monotoneOptionEquiv)

/-- There are 2 monotone Boolean functions of 0 variables. -/
@[simp]
theorem dedekind_zero : dedekind 0 = 2 := by
  rw [dedekind, Nat.card_eq_fintype_card]
  decide +kernel

/-- There are 3 monotone Boolean functions of 1 variable. -/
@[simp]
theorem dedekind_one : dedekind 1 = 3 := by
  rw [dedekind, Nat.card_eq_fintype_card]
  decide +kernel

/-- There are 6 monotone Boolean functions of 2 variables. -/
theorem dedekind_two : dedekind 2 = 6 := by
  rw [dedekind, Nat.card_eq_fintype_card]
  decide +kernel

/-- There are 20 monotone Boolean functions of 3 variables. -/
theorem dedekind_three : dedekind 3 = 20 := by
  rw [dedekind, Nat.card_eq_fintype_card]
  decide +kernel

/-- There are 168 monotone Boolean functions of 4 variables. -/
theorem dedekind_four : dedekind 4 = 168 := by
  rw [dedekind_succ, Nat.card_eq_fintype_card]
  decide +kernel

end TauCeti
