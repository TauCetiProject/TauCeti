/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import TauCeti.RingTheory.RamificationInertia.PrimeCounts
import TauCeti.RingTheory.IsGaloisGroup.IntegralClosure

/-!
# Prime counts after a finite Galois extension

A finite Galois extension multiplies the number of primes above a rational prime by at most
its relative degree, even when the lower field is an infinite algebraic extension of `ℚ`.
-/

public section

open NumberField

namespace Ideal

/-- The number of primes above a rational ideal grows by at most the relative degree in a
finite Galois extension of algebraic extensions of `ℚ`. -/
theorem encard_primesOver_ringOfIntegers_le_mul (p : Ideal ℤ) (K L : Type*) [Field K] [Field L]
    [CharZero K] [Algebra K L] [Algebra.IsAlgebraic ℚ K] [FiniteDimensional K L]
    [IsGalois K L] :
    (p.primesOver (𝓞 L)).encard ≤ (p.primesOver (𝓞 K)).encard * Module.finrank K L := by
  have : CharZero L := Algebra.charZero_of_charZero K L
  have : IsGaloisGroup Gal(L/K) (𝓞 K) (𝓞 L) :=
    IsGaloisGroup.of_isIntegralClosure_tower Gal(L/K) ℤ ℚ K L (𝓞 K) (𝓞 L)
  simpa only [IsGaloisGroup.card_eq_finrank Gal(L/K) K L] using
    p.encard_primesOver_le_mul_of_isInvariant (B := 𝓞 K) (G := Gal(L/K))

end Ideal
