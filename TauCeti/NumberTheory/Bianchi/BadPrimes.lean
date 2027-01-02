/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm

/-!
# Level and field bad primes for Bianchi groups

For a number field `K`, the **level norm** `N𝔫` is the absolute norm `#(𝓞_K / 𝔫)` of a nonzero
level ideal `𝔫`. The **level bad primes** are the rational primes dividing `N𝔫`, and the **field
bad primes** are the rational primes dividing the discriminant `d_K`. These are the two rational
prime support filters of the LMFDB for Bianchi modular forms.

## Main definitions

* `TauCeti.Bianchi.levelNorm`: the level norm `N𝔫 = #(𝓞_K / 𝔫)`.
* `TauCeti.Bianchi.levelBadPrimes`: the rational primes dividing `N𝔫`.
* `TauCeti.Bianchi.fieldBadPrimes`: the rational primes dividing `d_K`.

## Main results

* `TauCeti.Bianchi.levelNorm_eq_zero_iff`, `levelNorm_ne_zero`: `N𝔫 = 0` exactly for the zero
  ideal.
* `TauCeti.Bianchi.mem_levelBadPrimes` and `mem_fieldBadPrimes`: prime membership in the two
  filters.
* `TauCeti.Bianchi.levelBadPrimes_top`: the unit level has no bad primes.
-/

public section

noncomputable section

open NumberField

namespace TauCeti.Bianchi

variable {K : Type*} [Field K] [NumberField K]

/-- The **level norm** `N𝔫 = #(𝓞_K / 𝔫)`, the absolute norm of the level ideal `𝔫`. -/
@[expose] def levelNorm (𝔫 : Ideal (𝓞 K)) : ℕ :=
  Ideal.absNorm 𝔫

/-- The **level bad primes** of `Γ₀(𝔫)`: the rational primes dividing the level norm `N𝔫`. -/
@[expose] def levelBadPrimes (𝔫 : Ideal (𝓞 K)) : Finset ℕ :=
  (levelNorm 𝔫).primeFactors

/-- The **field bad primes** of `K`: the rational primes dividing the field discriminant `d_K`. -/
@[expose] def fieldBadPrimes (K : Type*) [Field K] [NumberField K] : Finset ℕ :=
  (Int.natAbs (NumberField.discr K)).primeFactors

/-- The level norm is the absolute norm of the level ideal. -/
theorem levelNorm_eq_absNorm (𝔫 : Ideal (𝓞 K)) : levelNorm 𝔫 = Ideal.absNorm 𝔫 :=
  rfl

/-- The level norm vanishes exactly for the zero ideal. -/
theorem levelNorm_eq_zero_iff {𝔫 : Ideal (𝓞 K)} : levelNorm 𝔫 = 0 ↔ 𝔫 = ⊥ := by
  simp [levelNorm]

/-- The level norm of a nonzero ideal is nonzero. -/
theorem levelNorm_ne_zero {𝔫 : Ideal (𝓞 K)} (h𝔫 : 𝔫 ≠ ⊥) : levelNorm 𝔫 ≠ 0 :=
  levelNorm_eq_zero_iff.not.mpr h𝔫

/-- Membership in the level bad primes: rational primes dividing the level norm. -/
theorem mem_levelBadPrimes {𝔫 : Ideal (𝓞 K)} (h𝔫 : 𝔫 ≠ ⊥) {p : ℕ} :
    p ∈ levelBadPrimes 𝔫 ↔ p.Prime ∧ p ∣ levelNorm 𝔫 := by
  rw [levelBadPrimes, Nat.mem_primeFactors_of_ne_zero (levelNorm_ne_zero h𝔫)]

/-- Membership in the field bad primes: rational primes dividing the discriminant. -/
@[simp]
theorem mem_fieldBadPrimes {p : ℕ} :
    p ∈ fieldBadPrimes K ↔
      p.Prime ∧ p ∣ Int.natAbs (NumberField.discr K) := by
  rw [fieldBadPrimes, Nat.mem_primeFactors_of_ne_zero]
  exact Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero K)

/-- The unit level has no level bad primes. -/
@[simp]
theorem levelBadPrimes_top : levelBadPrimes (⊤ : Ideal (𝓞 K)) = ∅ := by
  simp [levelBadPrimes, levelNorm]

end TauCeti.Bianchi

end

end
