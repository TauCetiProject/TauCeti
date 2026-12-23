/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.KrullDimension.Polynomial
import TauCeti.RingTheory.Ideal.Height
import TauCeti.RingTheory.KrullDimension.Localization

/-!
# Heights of primes in Laurent polynomial rings

Over a Noetherian ring `R`, the ring `R[T;T⁻¹]` has Krull dimension at most `dim R + 1`
(`LaurentPolynomial.ringKrullDim_le`). If `R` has dimension at most one, then `R[T;T⁻¹]` has
dimension at most two (`LaurentPolynomial.ringKrullDim_le_two`), so its non-maximal primes have
height at most one (`Ideal.height_le_one_of_not_isMaximal_laurentPolynomial`).
-/

public section

open Polynomial

namespace LaurentPolynomial

section Noetherian

variable (R : Type*) [CommRing R] [IsNoetherianRing R]

/-- The Laurent polynomial ring over a Noetherian ring `R` has Krull dimension at most
`dim R + 1`, as a localization of `R[X]`. -/
theorem ringKrullDim_le : ringKrullDim R[T;T⁻¹] ≤ ringKrullDim R + 1 := by
  rw [← ringKrullDim_of_isNoetherianRing,
    TauCeti.ringKrullDim_localization_le_iff_height_le (Submonoid.powers (X : R[X]))]
  exact fun p _ _ ↦ Ideal.height_le_ringKrullDim_of_isPrime

variable [Ring.KrullDimLE 1 R]

/-- The Laurent polynomial ring over a Noetherian ring of Krull dimension at most one has Krull
dimension at most two. -/
theorem ringKrullDim_le_two : ringKrullDim R[T;T⁻¹] ≤ 2 :=
  (ringKrullDim_le R).trans <|
    (add_le_add_left (Ring.krullDimLE_iff.mp ‹_›) 1).trans_eq (by norm_num)

end Noetherian

end LaurentPolynomial

open scoped LaurentPolynomial in
/-- Over a Noetherian ring of Krull dimension at most one, a prime of the Laurent polynomial ring
that is not maximal has height at most one. -/
theorem Ideal.height_le_one_of_not_isMaximal_laurentPolynomial {R : Type*} [CommRing R]
    [IsNoetherianRing R] [Ring.KrullDimLE 1 R] (p : Ideal R[T;T⁻¹]) [p.IsPrime]
    (hp : ¬ p.IsMaximal) : p.height ≤ 1 :=
  p.height_le_one_of_not_isMaximal (LaurentPolynomial.ringKrullDim_le_two R) hp
