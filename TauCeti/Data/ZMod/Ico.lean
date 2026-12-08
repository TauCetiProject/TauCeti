/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import TauCeti.Algebra.CharP.Interval

/-!
# Integer intervals as residue systems modulo `n`

The natural numbers `k ∈ Ico 1 n` cast to nonzero residues in `ZMod n`. For a prime `p` these
residues are exactly the units of `ZMod p`, so a sum over `k ∈ Ico 1 p` of a function of the
residue `(k : ZMod p)` is the sum over `(ZMod p)ˣ`. This reindexing turns the
classical sums `∑_{k=1}^{p-1} f(k)` modulo `p` into sums over the multiplicative group of `𝔽_p`.
Likewise, for `n > 0`, any `n` consecutive integers represent each residue modulo `n` exactly once.

## Main results

* `ZMod.natCast_ne_zero_of_mem_Ico`: `(k : ZMod n) ≠ 0` for `k ∈ Ico 1 n`.
* `ZMod.sum_Ico_one_natCast_eq_sum_units`: `∑ k ∈ Ico 1 p, f k = ∑ u : (ZMod p)ˣ, f u`.
* `Int.sum_Ico_intCast_eq_sum_zmod`: for `n > 0`, the integers `a, …, a + n - 1` represent
  each residue modulo `n` once, so `∑ k ∈ Ico a (a + n), f k = ∑ x : ZMod n, f x`.
-/

public section

open Finset

namespace ZMod

/-- The residues `1, …, n - 1` are nonzero in `ZMod n`. -/
theorem natCast_ne_zero_of_mem_Ico {n k : ℕ} (hk : k ∈ Ico 1 n) : (k : ZMod n) ≠ 0 := by
  rw [mem_Ico] at hk
  rw [Ne, natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt hk.1 hk.2

/-- A sum over the residues `1, …, p - 1` is a sum over the units of `ZMod p`. -/
theorem sum_Ico_one_natCast_eq_sum_units {p : ℕ} [Fact p.Prime] {M : Type*} [AddCommMonoid M]
    (f : ZMod p → M) : ∑ k ∈ Ico 1 p, f k = ∑ u : (ZMod p)ˣ, f u :=
  sum_bij' (fun k hk ↦ Units.mk0 (k : ZMod p) (natCast_ne_zero_of_mem_Ico hk))
    (fun u _ ↦ (u : ZMod p).val) (fun _ _ ↦ mem_univ _)
    (fun u _ ↦ mem_Ico.2 ⟨Nat.pos_of_ne_zero ((val_ne_zero _).2 u.ne_zero), val_lt _⟩)
    (fun k hk ↦ by simp [val_natCast, Nat.mod_eq_of_lt (mem_Ico.1 hk).2])
    (fun u _ ↦ Units.ext (natCast_zmod_val _)) fun _ _ ↦ rfl

end ZMod

/-- **Summing over `n` consecutive integers.** For `n > 0` and any integer `a`, the integers
`a, …, a + n - 1` represent each residue modulo `n` exactly once, so a function of the residue
summed over them is its sum over `ZMod n`. -/
theorem Int.sum_Ico_intCast_eq_sum_zmod {n : ℕ} [NeZero n] {M : Type*} [AddCommMonoid M] (a : ℤ)
    (f : ZMod n → M) : ∑ k ∈ Ico a (a + n), f k = ∑ x : ZMod n, f x := by
  have hinj : Set.InjOn (Int.cast : ℤ → ZMod n) ↑(Ico a (a + n)) := by
    simpa only [coe_Ico] using
      (CharP.intCast_injOn_Ico_iff (ZMod n) n a (a + n)).2 (by omega)
  have hmap : Set.MapsTo (Int.cast : ℤ → ZMod n) ↑(Ico a (a + n)) ↑(univ : Finset (ZMod n)) :=
    fun _ _ ↦ mem_univ _
  exact sum_nbij (Int.cast : ℤ → ZMod n) hmap hinj
    (surjOn_of_injOn_of_card_le _ hmap hinj (by simp)) (fun _ _ ↦ rfl)
