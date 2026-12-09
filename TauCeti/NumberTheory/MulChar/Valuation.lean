/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.MulChar.Basic
public import Mathlib.RingTheory.Valuation.Basic
import TauCeti.RingTheory.Valuation.Basic

/-!
# Valuations of the values of multiplicative characters

The values of a multiplicative character of a monoid with finitely many units are `0` or roots of
unity, so every valuation of the coefficients is at most `1` on them.

## Main results

* `Valuation.map_mulChar_le_one`: the values of a multiplicative character of a monoid with
  finitely many units have valuation at most `1` for every valuation of the coefficients.
-/

public section

/-- The values of a multiplicative character of a monoid with finitely many units are `0` or roots
of unity, so they have valuation at most `1` for every valuation of the coefficients. -/
theorem Valuation.map_mulChar_le_one {M R Γ₀ : Type*} [CommMonoid M] [Finite Mˣ] [CommRing R]
    [LinearOrderedCommMonoidWithZero Γ₀] (v : Valuation R Γ₀) (χ : MulChar M R) (a : M) :
    v (χ a) ≤ 1 := by
  have := Fintype.ofFinite Mˣ
  by_cases ha : IsUnit a
  · refine (v.map_eq_one_of_pow_eq_one (n := Fintype.card Mˣ) Fintype.card_ne_zero ?_).le
    rw [← ha.unit_spec, ← MulChar.pow_apply_coe, χ.pow_card_eq_one, MulChar.one_apply_coe]
  · rw [χ.map_nonunit ha, map_zero]
    exact zero_le
