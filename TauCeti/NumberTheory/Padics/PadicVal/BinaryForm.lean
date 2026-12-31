/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
import TauCeti.Data.Rat.PrimitiveDenominator

/-!
# The `2`-adic valuation of the values of a binary quadratic form with odd coefficients

If `A`, `B` and `C` are odd integers, the form `A X² + B X Y + C Y²` has no nontrivial zero modulo
`2`. So its values at primitive integral points are odd, and its values at rational points have even
valuation at `2`.

## Main results

* `TauCeti.even_padicValRat_two_of_odd`: `A p² + B p q + C q²` has even valuation at `2` for
  rational numbers `p` and `q`.
-/

public section

namespace TauCeti

/-- A binary quadratic form with odd integral coefficients takes values of even valuation at `2` at
rational points. -/
theorem even_padicValRat_two_of_odd {A B C : ℤ} (hA : Odd A) (hB : Odd B) (hC : Odd C)
    {p q : ℚ} : Even (padicValRat 2 (A * p ^ 2 + B * (p * q) + C * q ^ 2)) := by
  by_cases h0 : (p, q, (0 : ℚ)) = 0
  · obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := by simpa using h0
    simp
  obtain ⟨g, P, Q, R, hg, rfl, rfl, hR, u, v, w, hprim⟩ := Rat.exists_eq_mul_intCast_primitive h0
  obtain rfl : R = 0 := by simpa [hg] using hR.symm
  have hodd : Odd (A * P ^ 2 + B * (P * Q) + C * Q ^ 2) := by
    have h : Odd P ∨ Odd Q := by
      by_contra! h
      have := ((h.1.mul_left u).add (h.2.mul_left v)).add (by simp : Even (w * 0))
      rw [hprim] at this
      exact Int.not_even_one this
    rcases Int.even_or_odd P with hP | hP
    · have hQ := h.resolve_left (Int.not_odd_iff_even.mpr hP)
      exact (((hP.pow_of_ne_zero two_ne_zero).mul_left A).add
        ((hP.mul_right Q).mul_left B)).add_odd (hC.mul hQ.pow)
    rcases Int.even_or_odd Q with hQ | hQ
    · exact ((hA.mul hP.pow).add_even ((hQ.mul_left P).mul_left B)).add_even
        ((hQ.pow_of_ne_zero two_ne_zero).mul_left C)
    · exact ((hA.mul hP.pow).add_odd (hB.mul (hP.mul hQ))).add_odd (hC.mul hQ.pow)
  have h1 : (A : ℚ) * (g * P) ^ 2 + B * (g * P * (g * Q)) + C * (g * Q) ^ 2 =
      ((A * P ^ 2 + B * (P * Q) + C * Q ^ 2 : ℤ) : ℚ) * g ^ 2 := by
    push_cast
    ring
  have h2 : padicValInt 2 (A * P ^ 2 + B * (P * Q) + C * Q ^ 2) = 0 :=
    padicValInt.eq_zero_of_not_dvd (by exact_mod_cast Int.two_dvd_ne_zero.mpr (Int.odd_iff.mp hodd))
  rw [h1, padicValRat.mul (Int.cast_ne_zero.mpr (by rintro h; simp [h] at hodd))
    (pow_ne_zero 2 hg), padicValRat.of_int, h2, padicValRat.pow]
  simp

end TauCeti
