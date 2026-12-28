/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LegendreSymbol.Basic
import TauCeti.FieldTheory.Finite.Card
import TauCeti.Algebra.BigOperators.GroupWithZero.Units
import TauCeti.Algebra.Ring.Card
import TauCeti.Algebra.Ring.GeomSum

/-!
# The Legendre symbol `(a | 3)`

The Legendre symbol `(a | 3)` depends only on `a` modulo `3`: it is `0` when `3 ∣ a`, `1` when
`a ≡ 1 (mod 3)` and `-1` when `a ≡ 2 (mod 3)`, since `1` is the only nonzero square modulo `3`.

## Main results

* `TauCeti.legendreSym_three`: `(a | 3)` for an integer `a`, by the residue of `a` modulo `3`.
* `TauCeti.legendreSym_three_natCast`: the same for a natural number `n`.
* `TauCeti.FiniteField.natCard_sq_sub_self_add_one_eq_zero`: the count of sixth cyclotomic
  roots in any finite field.
-/

public section

namespace TauCeti

/-- **The Legendre symbol `(a | 3)`** is `0`, `1` or `-1` according as `a` is `0`, `1` or `2`
modulo `3`. -/
theorem legendreSym_three (a : ℤ) :
    legendreSym 3 a = if a % 3 = 0 then 0 else if a % 3 = 1 then 1 else -1 := by
  rw [legendreSym.mod]
  rcases (by omega : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2) with h | h | h <;>
    · simp only [Nat.cast_ofNat, h]
      decide

/-- **The Legendre symbol `(n | 3)`** of a natural number `n` is `0`, `1` or `-1` according as
`n` is `0`, `1` or `2` modulo `3`. -/
theorem legendreSym_three_natCast (n : ℕ) :
    legendreSym 3 n = if n % 3 = 0 then 0 else if n % 3 = 1 then 1 else -1 := by
  rw [legendreSym_three]
  split_ifs <;> omega

open Finset

/-- Over a field of order `q` there are `1 + (q | 3)` distinct roots of the sixth cyclotomic
polynomial. This includes the double root at `-1` in characteristic three. -/
theorem FiniteField.natCard_sq_sub_self_add_one_eq_zero (F : Type*) [Field F] [Finite F] :
    (Nat.card {x : F // x ^ 2 - x + 1 = 0} : ℤ) = 1 + legendreSym 3 (Nat.card F) := by
  classical
  let := Fintype.ofFinite F
  rw [legendreSym_three_natCast, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype, ← sum_boole]
  by_cases h : (3 : F) = 0
  · have hd : 3 ∣ Fintype.card F := by
      by_contra hd
      exact natCast_ne_zero_of_not_dvd_natCard (R := F) Nat.prime_three
        (by rwa [Nat.card_eq_fintype_card]) (by simpa using h)
    have he (x : F) : x ^ 2 - x + 1 = 0 ↔ x = -1 := by
      rw [show x ^ 2 - x + 1 = (x + 1) ^ 2 - 3 * x by ring, h, zero_mul, sub_zero,
        sq_eq_zero_iff, eq_neg_iff_add_eq_zero]
    simp [he, Nat.mod_eq_zero_of_dvd hd]
  have hn : Fintype.card F % 3 ≠ 0 := by
    have hc := FiniteField.natCard_coprime_of_natCast_ne_zero (K := F) (n := 3) (by simpa using h)
    rw [Nat.card_eq_fintype_card] at hc
    exact fun hd ↦ Nat.prime_three.coprime_iff_not_dvd.mp hc.symm (Nat.dvd_of_mod_eq_zero hd)
  -- Negating a root gives a nonidentity cube root of unity.
  have he (u : Fˣ) : (u : F) ^ 2 - u + 1 = 0 ↔ orderOf (-u) = 3 := by
    rw [orderOf_eq_prime_iff, Units.ext_iff, Ne, Units.ext_iff]
    simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
    constructor
    · intro hu
      refine ⟨pow_three_eq_one_of_sq_add_add_one_eq_zero (by linear_combination hu), ?_⟩
      intro hu'
      rw [neg_eq_iff_eq_neg.mp hu'] at hu
      exact h (by linear_combination hu)
    · rintro ⟨hu, hu'⟩
      linear_combination sq_add_add_one_eq_zero_of_pow_three_eq_one hu hu'
  rw [Fintype.sum_eq_add_sum_units]
  simp only [zero_pow (by decide : 2 ≠ 0), sub_zero, zero_add, one_ne_zero, ite_false, he]
  simp only [← Equiv.neg_apply (G := Fˣ)]
  rw [Equiv.sum_comp (Equiv.neg Fˣ) (fun u ↦ if orderOf u = 3 then (1 : ℤ) else 0), sum_boole]
  have hp := Fintype.card_pos (α := F)
  split_ifs with h₀ h₁
  · contradiction
  · rw [IsCyclic.card_orderOf_eq_totient (by rw [Fintype.card_units]; omega)]
    decide
  · rw [filter_eq_empty_iff.mpr (by
      intro u _ hu
      have hd := orderOf_dvd_card (x := u)
      rw [hu, Fintype.card_units] at hd
      omega)]
    simp

end TauCeti
