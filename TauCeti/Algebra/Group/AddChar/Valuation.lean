/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.RingTheory.Valuation.Basic
import Mathlib.GroupTheory.OrderOfElement
import TauCeti.RingTheory.Valuation.Basic

/-!
# Valuations of the values of additive characters

The values of an additive character of a finite additive group are roots of unity, so every
valuation of the coefficients takes the value `1` on them.

## Main results

* `Valuation.map_addChar_eq_one`: the values of an additive character of a finite group have
  valuation `1` for every valuation of the coefficients.
-/

public section

/-- The values of an additive character of a finite additive group are roots of unity, so they
have valuation `1` for every valuation of the coefficients. -/
theorem Valuation.map_addChar_eq_one {A R Γ₀ : Type*} [AddGroup A] [Finite A] [Ring R]
    [LinearOrderedCommMonoidWithZero Γ₀] (v : Valuation R Γ₀) (ψ : AddChar A R) (a : A) :
    v (ψ a) = 1 := by
  have := Fintype.ofFinite A
  refine v.map_eq_one_of_pow_eq_one (n := Fintype.card A) Fintype.card_ne_zero ?_
  rw [← AddChar.map_nsmul_eq_pow, card_nsmul_eq_zero, AddChar.map_zero_eq_one]
