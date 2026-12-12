/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RayClassField
import TauCeti.NumberTheory.NumberField.Cyclotomic.IrreducibleOfUnramified
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Rational ramification and roots of unity in ray class fields

For a number field `K`, the ray class field of the purely finite modulus `(N)` can ramify over
`ℚ` only at primes dividing `N` or `NumberField.discr K`. Consequently it contains no primitive
`p`-th root of unity for an odd prime `p` dividing neither of those integers.

In particular, if `3 ∤ NumberField.discr K`, the level-two ray class field contains no primitive
cube root of unity. This excludes the extra cube-root factors when identifying conjugates of
small powers of CM values.

The ramification argument uses `IsAdmissibleModulus.isUnramifiedAt_of_notMem_support` for the
ray class field and `IsPrimitiveRoot.totient_le_ramificationIdx` for a cyclotomic subfield.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter VI, §6 (ramification of ray class fields).
* D. H. Shin, *Generation of class fields by Siegel–Ramachandra invariants*, Theorem 4.8
  (exclusion of cube roots of unity in the level-two ray class field).
-/

public section

open IsDedekindDomain NumberField
open TauCeti.GlobalNumberFields
open scoped NumberField

namespace TauCeti.ClassFieldTheory

variable {K : Type} [Field K] [NumberField K] {N p : ℕ} [NeZero N]

/-- A rational prime dividing neither the level nor the base discriminant remains unramified
in the ray class field of `(N)`. -/
theorem not_dvd_discr_rayClassField_spanNat (hp : p.Prime) (hN : ¬ p ∣ N)
    (hD : ¬ (p : ℤ) ∣ discr K) :
    ¬ (p : ℤ) ∣ discr (rayClassField (Modulus.spanNat K N)) := by
  let L := rayClassField (Modulus.spanNat K N)
  apply (not_dvd_discr_iff_forall_mem L (𝓞 L) (Nat.prime_iff_prime_int.mp hp)).mpr
  intro P hP hpP
  have : P.IsPrime := hP
  simp only [Int.cast_natCast] at hpP
  have hP0 : P ≠ ⊥ := by
    intro h
    rw [h, Ideal.mem_bot] at hpP
    exact (Nat.cast_ne_zero.mpr hp.ne_zero) hpP
  let w : HeightOneSpectrum (𝓞 L) := ⟨P, hP, hP0⟩
  let v := w.under (𝓞 K)
  have hpv : (p : 𝓞 K) ∈ v.asIdeal := by
    rw [HeightOneSpectrum.under_asIdeal, Ideal.mem_under, map_natCast]
    exact hpP
  have hNv : (N : 𝓞 K) ∉ v.asIdeal :=
    Ideal.IsPrime.notMem_of_isCoprime_of_mem
      (by simpa using ((hp.coprime_iff_not_dvd.mpr hN).isCoprime.map
        (Int.castRingHom (𝓞 K)))) hpv
  have hv : v ∉ (Modulus.spanNat K N).support := by
    simpa only [Modulus.mem_support_iff, Modulus.spanNat_finitePart,
      Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem] using hNv
  have : Algebra.IsUnramifiedAt ℤ v.asIdeal :=
    (not_dvd_discr_iff_forall_mem K (𝓞 K) (Nat.prime_iff_prime_int.mp hp)).mp hD
      v.asIdeal v.isPrime (by simpa using hpv)
  have : P.LiesOver v.asIdeal := ⟨HeightOneSpectrum.under_asIdeal _ w⟩
  have : Algebra.IsUnramifiedAt (𝓞 K) P :=
    (isAdmissibleModulus_rayClassField (Modulus.spanNat K N)).isUnramifiedAt_of_notMem_support hv w
  exact Algebra.IsUnramifiedAt.comp v.asIdeal P

/-- The ray class field of `(N)` contains no primitive `p`-th root of unity when `p` is an
odd prime dividing neither `N` nor the base discriminant. In particular, take `p = 3` and
`N = 2` to exclude primitive cube roots from the level-two ray class field. -/
theorem not_isPrimitiveRoot_rayClassField_spanNat (hp : p.Prime) (hp2 : 2 < p)
    (hN : ¬ p ∣ N) (hD : ¬ (p : ℤ) ∣ discr K)
    (ζ : rayClassField (Modulus.spanNat K N)) : ¬ IsPrimitiveRoot ζ p := by
  intro hζ
  let L := rayClassField (Modulus.spanNat K N)
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨P, hP, hPp⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral
    (Ideal.span {(p : ℤ)}) (S := 𝓞 L)
  have hζ' : IsPrimitiveRoot ζ (p ^ (0 + 1)) := by simpa using hζ
  have hram := hζ'.totient_le_ramificationIdx P
  have hur := (not_dvd_discr_iff_isUnramifiedIn L (𝓞 L)
    (Nat.prime_iff_prime_int.mp hp)).mp (not_dvd_discr_rayClassField_spanNat hp hN hD)
  have : Algebra.IsUnramifiedAt ℤ P := hur P inferInstance inferInstance
  rw [Ideal.ramificationIdx_eq_one_of_isUnramifiedAt] at hram
  simp only [Nat.zero_add, pow_one, Nat.totient_prime hp] at hram
  omega

end TauCeti.ClassFieldTheory
