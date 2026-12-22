/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Pairing

/-!
# Square shells of the natural-number pairing function

`Nat.pair` lists `ℕ × ℕ` square shell by square shell: the pairs with both coordinates below `n`
are exactly those sent below `n ^ 2` (`Nat.pair_lt_sq_iff`). Thus the square corner
`Fin n × Fin n` of an array indexed by `ℕ × ℕ` is the initial segment of length `n ^ 2` of its
`Nat.unpair` enumeration, and a sum over the corner is a sum over that initial segment
(`Nat.sum_fin_prod_fin_eq_sum_range_sq`). This turns statements about the averages of a sequence,
such as the strong law of large numbers, into statements about the averages over the square
corners of an array.
-/

public section

open Finset

namespace Nat

/-- `Nat.pair` enumerates `ℕ × ℕ` square shell by square shell: a pair is sent below `n ^ 2`
exactly when both of its coordinates are below `n`. -/
@[simp]
theorem pair_lt_sq_iff {a b n : ℕ} : pair a b < n ^ 2 ↔ a < n ∧ b < n := by
  rw [← max_lt_iff]
  refine ⟨fun h ↦ (Nat.pow_lt_pow_iff_left two_ne_zero).mp ?_, fun h ↦ ?_⟩
  · exact ((Nat.le_add_right _ _).trans (max_sq_add_min_le_pair a b)).trans_lt h
  · exact (pair_lt_max_add_one_sq a b).trans_le (Nat.pow_le_pow_left h 2)

/-- A sum over the square corner `Fin n × Fin n` of `ℕ × ℕ` is the sum over the first `n ^ 2`
positions of the enumeration `Nat.unpair`, which lists `ℕ × ℕ` square shell by square shell. -/
theorem sum_fin_prod_fin_eq_sum_range_sq {E : Type*} [AddCommMonoid E] (n : ℕ)
    (f : ℕ × ℕ → E) :
    ∑ ij : Fin n × Fin n, f (ij.1, ij.2) = ∑ k ∈ range (n ^ 2), f k.unpair := by
  have hlt {k : ℕ} (hk : k ∈ range (n ^ 2)) : k.unpair.1 < n ∧ k.unpair.2 < n :=
    pair_lt_sq_iff.mp (by rwa [pair_unpair, ← mem_range])
  refine sum_bij' (fun ij _ ↦ pair ij.1 ij.2) (fun k hk ↦ (⟨_, (hlt hk).1⟩, ⟨_, (hlt hk).2⟩))
    (fun ij _ ↦ mem_range.mpr (pair_lt_sq_iff.mpr ⟨ij.1.isLt, ij.2.isLt⟩))
    (fun _ _ ↦ mem_univ _) (fun ij _ ↦ by simp) (fun k _ ↦ by simp) (fun ij _ ↦ by simp)

end Nat
