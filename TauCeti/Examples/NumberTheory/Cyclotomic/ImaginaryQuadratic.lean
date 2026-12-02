/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.NumberTheory.NumberField.CMField
import TauCeti.FieldTheory.Galois.Abelian.Basic
import TauCeti.NumberTheory.Cyclotomic.Basic
import TauCeti.NumberTheory.Cyclotomic.RootsOfUnity
import TauCeti.NumberTheory.NumberField.CMField.Extension

/-!
# Checks: cyclotomic extensions of an imaginary quadratic field

Let `K` be an imaginary quadratic field and `F = K(μ_n)`. Then `F` is abelian over `K` and over
`ℚ`, and it is a CM field. If `5 ∤ n`, for instance `n = 3p` for a prime `p > 5`, then `F` contains
no primitive fifth root of unity, although `K` itself may be ramified at `5`.

These are the properties of the field `F = K(μ_{3p})` in the OpenAI preprint *Modularity of
elliptic curves over imaginary quadratic fields* (4 October 2026), §5, p.11, where `ζ₅ ∉ F` is
proved by bounding the ramification index at `5`; here it follows from a degree count.
-/

namespace TauCeti.Examples.CyclotomicImaginaryQuadratic

variable {K F : Type*} [Field K] [NumberField K] [NumberField.IsTotallyComplex K]
  [Algebra.IsQuadraticExtension ℚ K] [Field F] [CharZero F] [Algebra K F] (n : ℕ)
  [IsCyclotomicExtension {n} K F]

/-- `K(μ_n) / K` is abelian. -/
example : IsAbelianGalois K F :=
  IsCyclotomicExtension.isAbelianGalois {n} K F

include K in
/-- `K(μ_n) / ℚ` is abelian. -/
example : IsAbelianGalois ℚ F :=
  IsCyclotomicExtension.isAbelianGalois_of_isAbelianGalois {n} ℚ K F

/-- An imaginary quadratic field is CM. -/
example : NumberField.IsCMField K := inferInstance

/-- `K(μ_n)` is a CM field. -/
example : NumberField.IsCMField F :=
  NumberField.IsCMField.of_isCyclotomicExtension {n} K F

/-- If `5 ∤ n`, then `K(μ_n)` contains no primitive fifth root of unity, as `φ(5) = 4 > 2`. -/
example (hn : ¬ 5 ∣ n) (ζ : F) : ¬ IsPrimitiveRoot ζ 5 := fun hζ ↦ by
  have h := hζ.totient_le_finrank_of_coprime (K := K) (n := n)
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_five).mpr hn)
  rw [Algebra.IsQuadraticExtension.finrank_eq_two, Nat.totient_prime Nat.prime_five] at h
  omega

/-- For `n = 3p` with `p > 5` prime, `K(μ_{3p})` contains no primitive fifth root of unity. -/
example {p : ℕ} (hp : p.Prime) (hp5 : 5 < p) [IsCyclotomicExtension {3 * p} K F] (ζ : F) :
    ¬ IsPrimitiveRoot ζ 5 := fun hζ ↦ by
  have hcop : Nat.Coprime 5 (3 * p) := Nat.Coprime.mul_right (by norm_num)
    ((Nat.coprime_primes Nat.prime_five hp).mpr hp5.ne)
  have h := hζ.totient_le_finrank_of_coprime (K := K) hcop
  rw [Algebra.IsQuadraticExtension.finrank_eq_two, Nat.totient_prime Nat.prime_five] at h
  omega

end TauCeti.Examples.CyclotomicImaginaryQuadratic
