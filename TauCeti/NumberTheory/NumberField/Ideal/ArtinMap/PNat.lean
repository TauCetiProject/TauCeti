/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Abelian
public import TauCeti.Data.PNat.PrimesLift
public import TauCeti.NumberTheory.NumberField.Ideal.ArtinMap
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.Unramified.LocalizationAway
import TauCeti.NumberTheory.Padics.HeightOneSpectrum
import TauCeti.RingTheory.Ideal.LiesOver

/-!
# The Artin map of an abelian number field at positive integers

Let `K` be an abelian number field and `Δ` an integer divisible by the discriminant of `K`. The
rational primes `p ∤ Δ` are unramified in `K`, so each has an Artin automorphism. Extending by the
identity at the primes `p ∣ Δ` and multiplicatively gives a monoid homomorphism `ℕ+ →* Gal(K/ℚ)`.

## Main definitions

* `NumberField.artinAut hΔ`: the monoid homomorphism `ℕ+ →* Gal(K/ℚ)` given by the Artin
  automorphisms at the primes `p ∤ Δ` and the identity at the primes `p ∣ Δ`.

## Main results

* `NumberField.artinAut_eq_one_of_dvd`: the value at a prime `p ∣ Δ`.
* `NumberField.isArithFrobAt_artinAut`, `NumberField.artinAut_eq_of_isArithFrobAt`: the
  characterization of `artinAut hΔ p` for `p ∤ Δ`.
-/

public section

open Ideal IsDedekindDomain TauCeti

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] [IsAbelianGalois ℚ K] {Δ : ℤ}

open NumberFieldArithmetic

omit [IsAbelianGalois ℚ K] in
private theorem isUnramifiedAt_int (hΔ : discr K ∣ Δ) {p : Nat.Primes}
    (hp : ¬ ((p : ℕ) : ℤ) ∣ Δ) (Q : Ideal (𝓞 K)) [Q.IsPrime] (hpQ : ((p : ℕ) : 𝓞 K) ∈ Q) :
    Algebra.IsUnramifiedAt ℤ Q :=
  (not_dvd_discr_iff_forall_mem K (𝓞 K) (Nat.prime_iff_prime_int.mp p.property)).mp
    (fun h ↦ hp (h.trans hΔ)) Q ‹_› (by simpa using hpQ)

omit [IsAbelianGalois ℚ K] in
private theorem isUnramifiedAt_primesEquiv_symm (hΔ : discr K ∣ Δ) {p : Nat.Primes}
    (hp : ¬ ((p : ℕ) : ℤ) ∣ Δ) (Q : Ideal (𝓞 K)) [Q.IsPrime]
    [Q.LiesOver ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p).asIdeal] :
    Algebra.IsUnramifiedAt (𝓞 ℚ) Q := by
  rw [isUnramifiedAt_ringOfIntegers_rat_iff]
  have := (Rat.HeightOneSpectrum.liesOver_asIdeal_iff IsPrime.ne_top' _).mp ‹_›
  rw [Rat.HeightOneSpectrum.natGenerator_primesEquiv_symm] at this
  exact isUnramifiedAt_int hΔ hp Q this

open scoped Classical in
/-- **Artin automorphisms.** Let `K / ℚ` be abelian and `discr K ∣ Δ`. This is the monoid
homomorphism `ℕ+ →* Gal(K/ℚ)` that sends a prime `p ∤ Δ` to the Artin automorphism of `K` at `p`
and a prime `p ∣ Δ` to the identity. So the image of `m` is `∏ p ∤ Δ, Frob_p ^ v_p(m)`. -/
noncomputable def artinAut (hΔ : discr K ∣ Δ) : ℕ+ →* (K ≃ₐ[ℚ] K) :=
  pnatPrimesLift (fun p ↦ if hp : ((p : ℕ) : ℤ) ∣ Δ then 1 else
    artinElement (fun _ _ ↦ mul_comm' _ _)
      ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p).asIdeal
      fun Q _ _ ↦ isUnramifiedAt_primesEquiv_symm hΔ hp Q) fun _ _ ↦ mul_comm' _ _

/-- For a prime `p ∣ Δ` the automorphism `artinAut hΔ p` is the identity. -/
theorem artinAut_eq_one_of_dvd (hΔ : discr K ∣ Δ) {p : Nat.Primes}
    (h : ((p : ℕ) : ℤ) ∣ Δ) : artinAut (K := K) hΔ p = 1 :=
  (pnatPrimesLift_apply_prime _ _ p).trans (dite_eq_left h)

/-- For a prime `p ∤ Δ` the automorphism `artinAut hΔ p` is a Frobenius at every prime above `p`. -/
theorem isArithFrobAt_artinAut (hΔ : discr K ∣ Δ) {p : Nat.Primes}
    (h : ¬ ((p : ℕ) : ℤ) ∣ Δ)
    (Q : Ideal (𝓞 K)) [Q.IsPrime] [Q.LiesOver (span {((p : ℕ) : ℤ)})] :
    IsArithFrobAt ℤ (artinAut hΔ (p : ℕ+)) Q := by
  have : Q.LiesOver ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p).asIdeal := by
    rw [Rat.HeightOneSpectrum.liesOver_asIdeal_iff IsPrime.ne_top',
      Rat.HeightOneSpectrum.natGenerator_primesEquiv_symm]
    exact (natCast_mem_iff_dvd_of_liesOver Q).mpr dvd_rfl
  rw [← isArithFrobAt_ringOfIntegers_rat_iff]
  have e : artinAut (K := K) hΔ p = _ :=
    (pnatPrimesLift_apply_prime _ _ p).trans (dite_eq_right h)
  rw [e]
  exact isArithFrobAt_artinElement _ _ _ Q

/-- For a prime `p ∤ Δ` the automorphism `artinAut hΔ p` is the only Frobenius at a prime above
`p`. -/
theorem artinAut_eq_of_isArithFrobAt (hΔ : discr K ∣ Δ) {p : Nat.Primes}
    (h : ¬ ((p : ℕ) : ℤ) ∣ Δ)
    (Q : Ideal (𝓞 K)) [Q.IsPrime] [Q.LiesOver (span {((p : ℕ) : ℤ)})] {σ : K ≃ₐ[ℚ] K}
    (hσ : IsArithFrobAt ℤ σ Q) : artinAut hΔ (p : ℕ+) = σ := by
  have hu : Algebra.IsUnramifiedAt ℤ Q :=
    isUnramifiedAt_int hΔ h Q ((natCast_mem_iff_dvd_of_liesOver Q).mpr dvd_rfl)
  rw [← isUnramifiedAt_ringOfIntegers_rat_iff] at hu
  exact isArithFrobAt_eq_of_isUnramifiedAt
    ((isArithFrobAt_ringOfIntegers_rat_iff _ Q).mpr (isArithFrobAt_artinAut hΔ h Q))
    ((isArithFrobAt_ringOfIntegers_rat_iff _ Q).mpr hσ)

end NumberField
