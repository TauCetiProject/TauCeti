/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.ClassNumber
import TauCeti.FieldTheory.Galois.Basic
import TauCeti.NumberTheory.Chebotarev.Density.NormCongruence

/-!
# Split primes in square residue classes in a quadratic field

In a quadratic field every invertible square residue class modulo a positive integer
contains infinitely many split primes. Indeed, squaring an automorphism of the cyclotomic
compositum kills its restriction to the quadratic field and squares its cyclotomic character.
Thus the Chebotarev theorem with a norm congruence applies even when the quadratic field
is contained in the cyclotomic field.

For an odd modulus `p ≥ 5`, the square `4` gives split primes `ℓ` with `p ∤ ℓ - 1`.
Excluding primes dividing the class number or the norm of a conductor gives the
auxiliary primes used to form anticyclotomic twists of CM characters.

## References

* A. Burungale, S. Kobayashi and K. Ota, *Rubin's conjecture on local units in the
  anticyclotomic tower at inert primes*, Ann. of Math. 194 (2021), §3.0.2, p. 951.
-/

public section

open NumberField
open scoped nonZeroDivisors

namespace TauCeti.NumberField

variable (K : Type*) [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]

/-- Every square of a unit modulo `m` occurs as the residue of infinitely many rational
primes splitting in the quadratic field `K`, even when `m` and the discriminant have
common factors. -/
theorem infinite_setOf_prime_natCast_eq_sq_and_ncard_primesOver_eq_two
    {m : ℕ} [NeZero m] (b : (ZMod m)ˣ) :
    {ℓ : ℕ | ℓ.Prime ∧ (ℓ : ZMod m) = (b : ZMod m) ^ 2 ∧
      ((Ideal.span {(ℓ : ℤ)}).primesOver (𝓞 K)).ncard = 2}.Infinite := by
  have hsq (g : Gal(K/ℚ)) : g ^ 2 ∈ commutator Gal(K/ℚ) := by
    rw [sq, Algebra.IsQuadraticExtension.algEquiv_mul_self]
    exact one_mem _
  simpa only [Algebra.IsQuadraticExtension.finrank_eq_two ℚ K] using
    Chebotarev.infinite_setOf_prime_natCast_eq_pow_and_ncard_primesOver_eq_finrank K hsq b

/-- For each odd `p ≥ 5` and each finite set `S`, infinitely many primes `ℓ ≥ 5` outside
`S` split in `K` and satisfy `p ∤ ℓ - 1`. -/
theorem infinite_setOf_split_prime_notMem_and_not_dvd_sub_one
    {p : ℕ} (hp : Odd p) (hp5 : 5 ≤ p) {S : Set ℕ} (hS : S.Finite) :
    {ℓ : ℕ | ℓ.Prime ∧ ℓ ∉ S ∧ 5 ≤ ℓ ∧
      ((Ideal.span {(ℓ : ℤ)}).primesOver (𝓞 K)).ncard = 2 ∧ ¬ p ∣ ℓ - 1}.Infinite := by
  have : NeZero p := ⟨by omega⟩
  have h := infinite_setOf_prime_natCast_eq_sq_and_ncard_primesOver_eq_two K
    (ZMod.unitOfCoprime 2 hp.coprime_two_left)
  refine (h.sdiff (hS.union (Set.finite_Iio 5))).mono ?_
  rintro ℓ ⟨⟨hℓ, hres, hsplit⟩, hout⟩
  obtain ⟨hnot, hge⟩ := not_or.mp hout
  refine ⟨hℓ, hnot, le_of_not_gt hge, hsplit, fun hdvd ↦ ?_⟩
  have hfour : ℓ ≡ 4 [MOD p] := by
    rw [← ZMod.natCast_eq_natCast_iff, hres, ZMod.coe_unitOfCoprime]
    norm_num
  have hone := (Nat.modEq_iff_dvd' hℓ.one_lt.le).mpr hdvd
  exact (by decide : (1 : ℕ) ≠ 4) ((hone.trans hfour).eq_of_lt_of_lt (by omega) (by omega))

/-- Infinitely many auxiliary split primes for a conductor `𝔣` avoid both the class number
and the norm of `𝔣` and satisfy `p ∤ ℓ - 1`. -/
theorem infinite_setOf_split_prime_not_dvd_classNumber_mul_absNorm_and_not_dvd_sub_one
    {p : ℕ} (hp : Odd p) (hp5 : 5 ≤ p) (𝔣 : (Ideal (𝓞 K))⁰) :
    {ℓ : ℕ | ℓ.Prime ∧ 5 ≤ ℓ ∧ ((Ideal.span {(ℓ : ℤ)}).primesOver (𝓞 K)).ncard = 2 ∧
      ¬ ℓ ∣ classNumber K * Ideal.absNorm (𝔣 : Ideal (𝓞 K)) ∧ ¬ p ∣ ℓ - 1}.Infinite := by
  have hn := mul_ne_zero (classNumber_ne_zero K) (Ideal.absNorm_ne_zero_of_nonZeroDivisors 𝔣)
  refine (infinite_setOf_split_prime_notMem_and_not_dvd_sub_one K hp hp5
    (classNumber K * Ideal.absNorm (𝔣 : Ideal (𝓞 K))).primeFactors.finite_toSet).mono ?_
  rintro ℓ ⟨hℓ, hout, hge, hsplit, hpℓ⟩
  exact ⟨hℓ, hge, hsplit, fun hdvd ↦ hout (hℓ.mem_primeFactors hdvd hn), hpℓ⟩

end TauCeti.NumberField
