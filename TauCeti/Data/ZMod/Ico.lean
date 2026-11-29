/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import TauCeti.Data.ZMod.FinEquiv

/-!
# The nonzero residues `1, …, n - 1`

The natural numbers `k ∈ Ico 1 n` cast to nonzero residues in `ZMod n`. For a prime `p` these
residues are exactly the units of `ZMod p`, so a sum over `k ∈ Ico 1 p` of a function of the
residue `(k : ZMod p)` is the sum over `(ZMod p)ˣ`. This reindexing turns the
classical sums `∑_{k=1}^{p-1} f(k)` modulo `p` into sums over the multiplicative group of `𝔽_p`.

## Main results

* `ZMod.natCast_ne_zero_of_mem_Ico`: `(k : ZMod n) ≠ 0` for `k ∈ Ico 1 n`.
* `ZMod.sum_val_erase_zero_eq_sum_Ico`: sums over the nonzero representatives in `Ico 1 n`.
  This uses the full representative reindexing `ZMod.sum_val_eq_sum_range`.
* `ZMod.sum_Ico_one_natCast_eq_sum_units`: `∑ k ∈ Ico 1 p, f k = ∑ u : (ZMod p)ˣ, f u`.
-/

public section

open Finset

namespace ZMod

/-- The residues `1, …, n - 1` are nonzero in `ZMod n`. -/
theorem natCast_ne_zero_of_mem_Ico {n k : ℕ} (hk : k ∈ Ico 1 n) : (k : ZMod n) ≠ 0 := by
  rw [mem_Ico] at hk
  rw [Ne, natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt hk.1 hk.2

/-- Summing a function of the nonzero representatives modulo `n` gives its sum over
`1, …, n - 1`. -/
theorem sum_val_erase_zero_eq_sum_Ico {n : ℕ} [NeZero n] {M : Type*} [AddCommMonoid M]
    (f : ℕ → M) : ∑ k ∈ univ.erase (0 : ZMod n), f k.val = ∑ k ∈ Ico 1 n, f k := by
  let g (j : ℕ) := if j = 0 then 0 else f j
  have hzero : g 0 = 0 := ite_eq_left rfl
  calc
    ∑ k ∈ univ.erase (0 : ZMod n), f k.val =
        ∑ k ∈ univ.erase (0 : ZMod n), g k.val :=
      sum_congr rfl fun k hk ↦ (ite_eq_right ((val_ne_zero k).2 (mem_erase.mp hk).1)).symm
    _ = ∑ k : ZMod n, g k.val := by
      simpa only [val_zero, hzero, add_zero] using
        sum_erase_add univ (fun k : ZMod n ↦ g k.val) (mem_univ 0)
    _ = ∑ j ∈ range n, g j := sum_val_eq_sum_range g
    _ = ∑ j ∈ Ico 1 n, f j := by
      rw [sum_range_eq_add_Ico g (NeZero.pos n), hzero, zero_add]
      exact sum_congr rfl fun j hj ↦ ite_eq_right (Nat.ne_of_gt (mem_Ico.mp hj).1)

/-- A sum over the residues `1, …, p - 1` is a sum over the units of `ZMod p`. -/
theorem sum_Ico_one_natCast_eq_sum_units {p : ℕ} [Fact p.Prime] {M : Type*} [AddCommMonoid M]
    (f : ZMod p → M) : ∑ k ∈ Ico 1 p, f k = ∑ u : (ZMod p)ˣ, f u :=
  sum_bij' (fun k hk ↦ Units.mk0 (k : ZMod p) (natCast_ne_zero_of_mem_Ico hk))
    (fun u _ ↦ (u : ZMod p).val) (fun _ _ ↦ mem_univ _)
    (fun u _ ↦ mem_Ico.2 ⟨Nat.pos_of_ne_zero ((val_ne_zero _).2 u.ne_zero), val_lt _⟩)
    (fun k hk ↦ by simp [val_natCast, Nat.mod_eq_of_lt (mem_Ico.1 hk).2])
    (fun u _ ↦ Units.ext (natCast_zmod_val _)) fun _ _ ↦ rfl

end ZMod
