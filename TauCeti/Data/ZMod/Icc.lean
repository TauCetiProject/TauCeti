/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Field.ZMod

/-!
# Residues of an interval of natural numbers in `ZMod p`

## Main results

* `ZMod.card_image_natCast_Icc`: for `b < p`, the residues of `a, …, b` in `ZMod p` are
  `b + 1 - a` distinct elements.
* `ZMod.injOn_natCast_sq_Iic`: for a prime `p`, the squares of `0, …, ⌊p / 2⌋` are distinct in
  `ZMod p`.
-/

public section

open Finset

namespace ZMod

/-- For `b < p`, the residues of `a, …, b` in `ZMod p` are `b + 1 - a` distinct elements. -/
theorem card_image_natCast_Icc {p a b : ℕ} (hb : b < p) :
    #((Icc a b).image ((↑) : ℕ → ZMod p)) = b + 1 - a := by
  rw [card_image_of_injOn ((CharP.natCast_injOn_Iio (ZMod p) p).mono fun u hu ↦
    Set.mem_Iio.2 ((mem_Icc.1 (mem_coe.1 hu)).2.trans_lt hb)), Nat.card_Icc]

/-- For a prime `p`, the squares of the natural numbers `0, …, ⌊p / 2⌋` are distinct modulo `p`. -/
theorem injOn_natCast_sq_Iic (p : ℕ) [Fact p.Prime] :
    Set.InjOn (fun x : ℕ ↦ (x : ZMod p) ^ 2) (Set.Iic (p / 2)) := by
  have hp := (Fact.out : p.Prime).pos
  intro x hx y hy hxy
  rw [Set.mem_Iic] at hx hy
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hxy with h | h
  · exact CharP.natCast_injOn_Iio (ZMod p) p (Set.mem_Iio.2 (by omega)) (Set.mem_Iio.2 (by omega)) h
  · -- Here `p ∣ x + y ≤ p`, so `x = y = 0` or `x = y = p / 2`.
    obtain ⟨k, hk⟩ : p ∣ x + y :=
      (natCast_eq_zero_iff _ _).1 (by rw [Nat.cast_add, h, neg_add_cancel])
    have hk1 : k ≤ 1 := Nat.le_of_mul_le_mul_left (by omega) hp
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hk1 with rfl | rfl <;> omega

end ZMod
