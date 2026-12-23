/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Localization.Integral
import TauCeti.Algebra.Polynomial.Laurent.Noetherian
import TauCeti.RingTheory.Ideal.Height
import TauCeti.RingTheory.Jacobson.Int
import TauCeti.RingTheory.KrullDimension.Localization

/-!
# Heights of primes in Laurent polynomial rings

Over a Noetherian ring `R`, the ring `R[T;T⁻¹]` has Krull dimension at most `dim R + 1`
(`LaurentPolynomial.ringKrullDim_le`). If `R` has dimension at most one, then `R[T;T⁻¹]` has
dimension at most two (`LaurentPolynomial.ringKrullDim_le_two`), so its non-maximal primes have
height at most one (`LaurentPolynomial.height_le_one_of_not_isMaximal`).

For `R = ℤ` this applies to the kernel of `ℤ[T;T⁻¹] → k` for many fields `k`. The residue fields
of `ℤ[T;T⁻¹]` at maximal ideals are finite, so the kernel is not maximal when

* `k` has characteristic zero (`LaurentPolynomial.not_isMaximal_ker_of_charZero`), whatever the
  image of `T`; or
* the image of `T` is transcendental over a subfield of `k`
  (`LaurentPolynomial.not_isMaximal_ker_of_transcendental`), in any characteristic.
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

variable {R}

/-- Over a Noetherian ring of Krull dimension at most one, a prime of the Laurent polynomial ring
that is not maximal has height at most one. -/
theorem height_le_one_of_not_isMaximal (p : Ideal R[T;T⁻¹]) [p.IsPrime] (hp : ¬ p.IsMaximal) :
    p.height ≤ 1 :=
  p.height_le_one_of_not_isMaximal (ringKrullDim_le_two R) hp

end Noetherian

section Int

variable (k : Type*) [Field k] [Algebra ℤ[T;T⁻¹] k]

variable {k} in
/-- If the kernel of `ℤ[T;T⁻¹] → k` is maximal, then the image of `ℤ[T;T⁻¹]` in `k` is integral
over `ℤ`. -/
theorem isIntegral_algebraMap_of_isMaximal_ker
    (hk : (RingHom.ker (algebraMap ℤ[T;T⁻¹] k)).IsMaximal) (x : ℤ[T;T⁻¹]) :
    IsIntegral ℤ (algebraMap ℤ[T;T⁻¹] k x) := by
  have := (RingHom.ker (algebraMap ℤ[T;T⁻¹] k)).finite_quotient_of_isMaximal_of_finiteType_int
  have h : IsIntegral ℤ (Ideal.Quotient.mk (RingHom.ker (algebraMap ℤ[T;T⁻¹] k)) x) :=
    Algebra.IsIntegral.isIntegral _
  simpa using h.map (RingHom.kerLift (algebraMap ℤ[T;T⁻¹] k)).toIntAlgHom

/-- The kernel of a homomorphism from `ℤ[T;T⁻¹]` to a field of characteristic zero is not
maximal. -/
theorem not_isMaximal_ker_of_charZero [CharZero k] :
    ¬ (RingHom.ker (algebraMap ℤ[T;T⁻¹] k)).IsMaximal := by
  intro hk
  obtain ⟨p, hp, h⟩ :=
    (RingHom.ker (algebraMap ℤ[T;T⁻¹] k)).exists_prime_natCast_mem_of_isMaximal_of_finiteType_int
  rw [RingHom.mem_ker, map_natCast, Nat.cast_eq_zero] at h
  exact hp.ne_zero h

variable {k} in
/-- The kernel of a homomorphism from `ℤ[T;T⁻¹]` to a field `k` is not maximal when the image of
`T` is transcendental over a subfield of `k`. -/
theorem not_isMaximal_ker_of_transcendental (F : Type*) [Field F] [Algebra F k]
    (hT : Transcendental F (algebraMap ℤ[T;T⁻¹] k (T 1))) :
    ¬ (RingHom.ker (algebraMap ℤ[T;T⁻¹] k)).IsMaximal := fun hk ↦
  hT (isIntegral_algebraMap_of_isMaximal_ker hk (T 1)).tower_top.isAlgebraic

end Int

end LaurentPolynomial
