/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.KrullDimension.Polynomial
import TauCeti.Algebra.MonoidAlgebra.KrullDimension
import TauCeti.RingTheory.Ideal.Height
import TauCeti.RingTheory.KrullDimension.Localization

/-!
# Heights of primes in Laurent polynomial rings

Over a Noetherian ring `R`, the ring `R[T;T⁻¹]` has Krull dimension at most `dim R + 1`
(`LaurentPolynomial.ringKrullDim_le`). Hence, if `R` has dimension at most `n`, the primes of
`R[T;T⁻¹]` that are not maximal have height at most `n`
(`Ideal.height_le_of_not_isMaximal_laurentPolynomial`). Over a field, the dimension is one
(`LaurentPolynomial.ringKrullDim_eq_one`).
-/

public section

open Polynomial

namespace LaurentPolynomial

/-- The Laurent polynomial ring over a Noetherian ring `R` has Krull dimension at most
`dim R + 1`, as a localization of `R[X]`. -/
theorem ringKrullDim_le (R : Type*) [CommRing R] [IsNoetherianRing R] :
    ringKrullDim R[T;T⁻¹] ≤ ringKrullDim R + 1 := by
  rw [← ringKrullDim_of_isNoetherianRing,
    TauCeti.ringKrullDim_localization_le_iff_height_le (Submonoid.powers (X : R[X]))]
  exact fun p _ _ ↦ Ideal.height_le_ringKrullDim_of_isPrime

/-- The Laurent polynomial ring over a field has Krull dimension one, as the group algebra of
`ℤ`. -/
theorem ringKrullDim_eq_one (K : Type*) [Field K] : ringKrullDim K[T;T⁻¹] = 1 :=
  (TauCeti.AddMonoidAlgebra.ringKrullDim_eq_finrank K ℤ).trans (by simp)

end LaurentPolynomial

open scoped LaurentPolynomial in
/-- Over a Noetherian ring of Krull dimension at most `n`, a prime of the Laurent polynomial ring
that is not maximal has height at most `n`. -/
theorem Ideal.height_le_of_not_isMaximal_laurentPolynomial {R : Type*} [CommRing R]
    [IsNoetherianRing R] {n : ℕ} [Ring.KrullDimLE n R] (p : Ideal R[T;T⁻¹]) [p.IsPrime]
    (hp : ¬ p.IsMaximal) : p.height ≤ n :=
  p.height_le_of_not_isMaximal ((LaurentPolynomial.ringKrullDim_le R).trans <|
    add_le_add_left (Ring.krullDimLE_iff.mp ‹_›) 1) hp
