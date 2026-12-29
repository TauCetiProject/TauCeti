/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Residues of half-open intervals

The natural numbers `k ∈ Ico 1 n` cast to nonzero residues in `ZMod n`. For a prime `p` these
residues are exactly the units of `ZMod p`, so a sum over `k ∈ Ico 1 p` of a function of the
residue `(k : ZMod p)` is the sum over `(ZMod p)ˣ`. This reindexing turns the
classical sums `∑_{k=1}^{p-1} f(k)` modulo `p` into sums over the multiplicative group of `𝔽_p`.
For positive `n`, any interval of `n` consecutive integers represents all the residues modulo `n`.

## Main results

* `ZMod.natCast_ne_zero_of_mem_Ico`: `(k : ZMod n) ≠ 0` for `k ∈ Ico 1 n`.
* `ZMod.sum_Ico_one_natCast_eq_sum_units`: `∑ k ∈ Ico 1 p, f k = ∑ u : (ZMod p)ˣ, f u`.
* `ZMod.sum_Ico_intCast_eq_sum`: sum over any `n` consecutive integers modulo `n`.
-/

public section

open Finset

namespace ZMod

/-- The residues `1, …, n - 1` are nonzero in `ZMod n`. -/
theorem natCast_ne_zero_of_mem_Ico {n k : ℕ} (hk : k ∈ Ico 1 n) : (k : ZMod n) ≠ 0 := by
  rw [mem_Ico] at hk
  rw [Ne, natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt hk.1 hk.2

/-- The least representatives of the nonzero residues modulo `q` run from `1` to `q - 1`. -/
theorem sum_val_erase_zero_eq_sum_Ico {q : ℕ} [NeZero q] {M : Type*} [AddCommMonoid M]
    (g : ℕ → M) : ∑ a ∈ univ.erase (0 : ZMod q), g a.val = ∑ b ∈ Ico 1 q, g b := by
  refine sum_nbij' val (Nat.cast : ℕ → ZMod q) ?_ ?_ ?_ ?_ ?_
  · exact fun a ha ↦ mem_Ico.mpr ⟨Nat.pos_of_ne_zero ((val_ne_zero a).mpr
      (mem_erase.mp ha).1), a.val_lt⟩
  · exact fun b hb ↦ mem_erase.mpr ⟨natCast_ne_zero_of_mem_Ico hb, mem_univ _⟩
  · exact fun a _ ↦ natCast_zmod_val a
  · exact fun _ hb ↦ val_natCast_of_lt (mem_Ico.mp hb).2
  · exact fun _ _ ↦ rfl

/-- A sum over the residues `1, …, p - 1` is a sum over the units of `ZMod p`. -/
theorem sum_Ico_one_natCast_eq_sum_units {p : ℕ} [Fact p.Prime] {M : Type*} [AddCommMonoid M]
    (f : ZMod p → M) : ∑ k ∈ Ico 1 p, f k = ∑ u : (ZMod p)ˣ, f u :=
  sum_bij' (fun k hk ↦ Units.mk0 (k : ZMod p) (natCast_ne_zero_of_mem_Ico hk))
    (fun u _ ↦ (u : ZMod p).val) (fun _ _ ↦ mem_univ _)
    (fun u _ ↦ mem_Ico.2 ⟨Nat.pos_of_ne_zero ((val_ne_zero _).2 u.ne_zero), val_lt _⟩)
    (fun k hk ↦ by simp [val_natCast, Nat.mod_eq_of_lt (mem_Ico.1 hk).2])
    (fun u _ ↦ Units.ext (natCast_zmod_val _)) fun _ _ ↦ rfl

/-- For positive `n`, summing a function of the residue over `n` consecutive integers is the sum
over `ZMod n`. -/
theorem sum_Ico_intCast_eq_sum {n : ℕ} [NeZero n] {M : Type*} [AddCommMonoid M]
    (a : ℤ) (f : ZMod n → M) : ∑ k ∈ Ico a (a + n), f (k : ZMod n) = ∑ z, f z := by
  refine sum_nbij' (fun k : ℤ ↦ (k : ZMod n)) (fun z ↦ a + ((z - (a : ZMod n)).val : ℤ))
    (fun _ _ ↦ mem_univ _) (fun z _ ↦ ?_) (fun k hk ↦ ?_) (fun z _ ↦ ?_) (fun _ _ ↦ rfl)
  · exact mem_Ico.2 ⟨by omega, by have := val_lt (z - (a : ZMod n)); omega⟩
  · obtain ⟨h₁, h₂⟩ := mem_Ico.1 hk
    rw [← Int.cast_sub, val_intCast, Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  · simp

end ZMod
