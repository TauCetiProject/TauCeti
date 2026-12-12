/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Three
public import TauCeti.RingTheory.Norm.Quadratic
import TauCeti.NumberTheory.NumberField.Cyclotomic.Finrank
import TauCeti.RingTheory.RootsOfUnity.CyclotomicUnits
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly

/-!
# Basic facts about the Eisenstein integers

Let `K = ℚ(ζ₃)`, so that `𝓞 K = ℤ[ζ]` for a primitive cube root of unity `ζ`. This file records
elementary facts about `ℤ[ζ]` complementing Mathlib's `Cyclotomic.Three`:

* `TauCeti.finrank_ringOfIntegers_three`: `𝓞 K` has rank `2` over `ℤ`;
* `IsPrimitiveRoot.toInteger_sub_one_dvd_three`: `ζ - 1`, the prime above `3`, divides `3`;
* `IsPrimitiveRoot.minpoly_toInteger_eq_X_sq_add_X_add_one`: the minimal polynomial of `ζ` over
  `ℤ` is `X² + X + 1`, in any field of characteristic zero;
* `IsPrimitiveRoot.trace_toInteger_of_three`, `IsPrimitiveRoot.norm_toInteger_of_three`: `ζ` has
  trace `-1` and norm `1`;
* `IsPrimitiveRoot.norm_intCast_add_intCast_mul_toInteger_of_three`: the norm of `a + b ζ` is
  `a² - ab + b²`.

That `(ζ - 1) ^ 2` divides `3` is the case `p = 3` of
`IsPrimitiveRoot.associated_sub_one_pow_prime`, and that every unit of `ℤ[ζ]` has norm `1` is the
case of the totally complex field `K` of `Units.norm_eq_one_of_isTotallyPositive`.
-/

public section

open NumberField Polynomial

namespace TauCeti

/-- The ring of integers of the third cyclotomic field has rank `2` over `ℤ`. -/
theorem finrank_ringOfIntegers_three {K : Type*} [Field K] [CharZero K]
    [IsCyclotomicExtension {3} ℚ K] : Module.finrank ℤ (𝓞 K) = 2 := by
  rw [IsCyclotomicExtension.Rat.finrank_ringOfIntegers 3 K, Nat.totient_prime Nat.prime_three]

end TauCeti

namespace IsPrimitiveRoot

variable {K : Type*} [Field K] {ζ : K} (hζ : IsPrimitiveRoot ζ 3)

/-- `ζ - 1`, the prime above `3`, divides `3` in `𝓞 K`: its square is associated to `3`
(`IsPrimitiveRoot.associated_sub_one_pow_prime`). -/
theorem toInteger_sub_one_dvd_three : hζ.toInteger - 1 ∣ (3 : 𝓞 K) := by
  have hsq : (hζ.toInteger - 1) ^ 2 ∣ (3 : 𝓞 K) := by
    simpa using hζ.toInteger_isPrimitiveRoot.associated_sub_one_pow_prime.dvd
  exact (dvd_pow_self _ two_ne_zero).trans hsq

/-- The minimal polynomial over `ℤ` of a primitive cube root of unity `ζ ∈ 𝓞 K` is
`X² + X + 1`, for any field `K` of characteristic zero. -/
theorem minpoly_toInteger_eq_X_sq_add_X_add_one [CharZero K] :
    minpoly ℤ hζ.toInteger = X ^ 2 + X + 1 := by
  rw [← RingOfIntegers.minpoly_coe, coe_toInteger, ← cyclotomic_eq_minpoly hζ (by norm_num),
    cyclotomic_three]

/-- The trace of `ζ` over `ℤ` is `-1`, read off from its minimal polynomial `X² + X + 1`. -/
@[simp]
theorem trace_toInteger_of_three [NumberField K] [IsCyclotomicExtension {3} ℚ K] :
    Algebra.trace ℤ (𝓞 K) hζ.toInteger = -1 := by
  have hdeg : (X ^ 2 + X + 1 : ℤ[X]).natDegree = 2 := by compute_degree!
  rw [← hζ.integralPowerBasis_gen, Algebra.trace_eq_matrix_trace hζ.integralPowerBasis.basis,
    Matrix.trace_eq_neg_charpoly_nextCoeff, charpoly_leftMulMatrix, integralPowerBasis_gen,
    minpoly_toInteger_eq_X_sq_add_X_add_one, nextCoeff_of_natDegree_pos (by lia), hdeg]
  simp [coeff_one]

/-- The norm of `ζ` over `ℤ` is `1`, read off from its minimal polynomial `X² + X + 1`. -/
@[simp]
theorem norm_toInteger_of_three [NumberField K] [IsCyclotomicExtension {3} ℚ K] :
    Algebra.norm ℤ hζ.toInteger = 1 := by
  rw [← hζ.integralPowerBasis_gen, Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly,
    integralPowerBasis_gen, integralPowerBasis_dim, minpoly_toInteger_eq_X_sq_add_X_add_one,
    Nat.totient_prime Nat.prime_three]
  simp

/-- The norm of `a + b ζ` in `𝓞 K = ℤ[ζ]` is `a² - ab + b²`. -/
@[simp]
theorem norm_intCast_add_intCast_mul_toInteger_of_three [NumberField K]
    [IsCyclotomicExtension {3} ℚ K] (a b : ℤ) :
    Algebra.norm ℤ ((a : 𝓞 K) + b * hζ.toInteger) = a ^ 2 - a * b + b ^ 2 := by
  have : Algebra.IsQuadraticExtension ℤ (𝓞 K) := ⟨TauCeti.finrank_ringOfIntegers_three⟩
  rw [← eq_intCast (algebraMap ℤ (𝓞 K)) a, ← eq_intCast (algebraMap ℤ (𝓞 K)) b,
    Algebra.IsQuadraticExtension.norm_algebraMap_add_algebraMap_mul, trace_toInteger_of_three,
    norm_toInteger_of_three]
  ring

end IsPrimitiveRoot
