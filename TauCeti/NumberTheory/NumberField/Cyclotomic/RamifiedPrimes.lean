/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
public import TauCeti.NumberTheory.Cyclotomic.OddLevel
public import TauCeti.NumberTheory.NumberField.RamifiedPrimes
import TauCeti.NumberTheory.NumberField.PrimeIdeal

/-!
# The ramified primes of a rational cyclotomic field

Let `K` be an `n`-th cyclotomic field over `ℚ`. Mathlib computes the ramification index of every
rational prime in `K` (`IsCyclotomicExtension.Rat.ramificationIdx_eq`): writing
`n = p ^ (k + 1) * m` with `p ∤ m`, it is `p ^ k * (p - 1)`, and it is `1` when `p ∤ n`. This
file reads off which primes ramify.

The answer is *not* "the primes dividing `n`". The prime `2` divides `6`, but it is unramified in
`ℚ(ζ₆) = ℚ(ζ₃)`: its ramification index is `2 ^ 0 * (2 - 1) = 1`. Exactly this exception occurs:
a prime `p` ramifies in `K` iff `p ∣ n`, and, when `p = 2`, also `4 ∣ n`. The statement becomes
"the primes dividing the level" once the level is normalised to be `≢ 2 mod 4`, as the conductor
of `K` always is: when `n ≡ 2 mod 4` the field `K` is also an `n / 2`-th cyclotomic field,
because `n / 2` is odd (`IsCyclotomicExtension.singleton_div_two_of_mod_four_eq_two`).

## Main results

Unless stated otherwise, the results are in the namespace `IsCyclotomicExtension.Rat`.

* `mem_ramifiedPrimes_iff`: `p` ramifies in `K` iff `p` is a prime dividing `n` and `4 ∣ n` in
  case `p = 2`.
* `ramifiedPrimes_eq_primeFactors`: if `n ≢ 2 mod 4`, the ramified primes are the prime factors
  of `n`.
* `ramifiedPrimes_eq_primeFactors_div_two`: if `n ≡ 2 mod 4`, the ramified primes are the prime
  factors of `n / 2`.
* `ramifiedPrimes_eq_singleton_three`: the only prime ramified in `ℚ(ζ₆)` is `3`.
* `IsPrimitiveRoot.mem_primesOver_span_zeta_sub_one_iff`: in a field containing `ℚ(ζ)`, with `ζ`
  of order `p ^ (k + 1)`, the primes containing `p` are those above `(ζ - 1)`, the only prime of
  `ℚ(ζ)` above `p`.
* `exists_prime_forall_natCast_mem_iff`: the `p ^ n`-th cyclotomic field has exactly one prime above
  `p`, and it is principal, for every `n`.
* `under_eq_under_of_natCast_mem`: the primes above `p` of an extension of the `p ^ n`-th cyclotomic
  field lie over the same prime of that field.

## References

* L. C. Washington, *Introduction to Cyclotomic Fields*, Chapter 2.
* J. Neukirch, *Algebraic Number Theory*, Chapter I, §10.
-/

public section

open NumberField

namespace IsCyclotomicExtension.Rat

variable {n : ℕ} [NeZero n] {K : Type*} [Field K] [NumberField K]

section Level

variable [IsCyclotomicExtension {n} ℚ K]

/-- **The ramified primes of a cyclotomic field.** A natural number `p` is a prime ramified in an
`n`-th cyclotomic field over `ℚ` exactly when `p` is a prime dividing `n` and, if `p = 2`, then
`4 ∣ n`. -/
theorem mem_ramifiedPrimes_iff {p : ℕ} :
    p ∈ ramifiedPrimes K ↔ p.Prime ∧ p ∣ n ∧ (p = 2 → 4 ∣ n) := by
  by_cases hp : p.Prime
  swap
  · simp [hp]
  have : Fact p.Prime := ⟨hp⟩
  rw [NumberField.mem_ramifiedPrimes_iff, and_iff_right hp, and_iff_right hp,
    Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one]
  obtain ⟨⟨P, _, _⟩⟩ := (Ideal.span {(p : ℤ)}).nonempty_primesOver (S := 𝓞 K)
  obtain ⟨e, m, hpm, hnm⟩ := Nat.exists_eq_pow_mul_and_not_dvd (NeZero.ne n) p hp.ne_one
  cases e with
  | zero =>
    rw [pow_zero, one_mul] at hnm
    subst hnm
    simp only [hpm, false_and, iff_false, not_not]
    intro Q _ _
    exact ramificationIdx_eq_of_not_dvd p K Q hpm
  | succ k =>
    have he (Q : Ideal (𝓞 K)) [Q.IsPrime] [Q.LiesOver (Ideal.span {(p : ℤ)})] :
        Ideal.ramificationIdx Q ℤ = p ^ k * (p - 1) :=
      ramificationIdx_eq n K Q hnm hpm
    have key : (∀ (Q : Ideal (𝓞 K)) [Q.IsPrime], Q.LiesOver (Ideal.span {(p : ℤ)}) →
        Ideal.ramificationIdx Q ℤ = 1) ↔ p ^ k * (p - 1) = 1 :=
      ⟨fun h ↦ he P ▸ h P ‹_›, fun h Q _ _ ↦ (he Q).trans h⟩
    have := hp.two_le
    subst hnm
    rw [key, mul_eq_one, Nat.pow_eq_one,
      and_iff_right (Dvd.dvd.mul_right (dvd_pow_self p k.succ_ne_zero) m)]
    constructor
    · rintro h rfl
      cases k with
      | zero => exact absurd ⟨Or.inr rfl, rfl⟩ h
      | succ j => exact ⟨2 ^ j * m, by ring⟩
    · rintro h ⟨hk, hp1⟩
      obtain rfl : p = 2 := by omega
      obtain rfl : k = 0 := by omega
      have := h rfl
      omega

/-- **Ramified primes at a level `≢ 2 mod 4`.** If `n ≢ 2 mod 4`, the primes ramified in an
`n`-th cyclotomic field over `ℚ` are exactly the prime factors of `n`. -/
theorem ramifiedPrimes_eq_primeFactors (hn : n % 4 ≠ 2) :
    ramifiedPrimes K = n.primeFactors := by
  ext p
  rw [mem_ramifiedPrimes_iff (n := n), Finset.mem_coe,
    Nat.mem_primeFactors_of_ne_zero (NeZero.ne n)]
  refine ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun h ↦ ⟨h.1, h.2, ?_⟩⟩
  rintro rfl
  have := h.2
  omega

omit [NeZero n] in
/-- **Ramified primes at a level `≡ 2 mod 4`.** If `n ≡ 2 mod 4`, the primes ramified in an
`n`-th cyclotomic field over `ℚ` are exactly the prime factors of `n / 2`: the field is also an
`n / 2`-th cyclotomic field, and `2` is unramified in it. -/
theorem ramifiedPrimes_eq_primeFactors_div_two (hn : n % 4 = 2) :
    ramifiedPrimes K = (n / 2).primeFactors := by
  have : IsCyclotomicExtension {n / 2} ℚ K :=
    IsCyclotomicExtension.singleton_div_two_of_mod_four_eq_two hn
  have : NeZero (n / 2) := ⟨by omega⟩
  exact ramifiedPrimes_eq_primeFactors (by omega)

end Level

/-- **`ℚ(ζ₆)` is unramified at `2`.** The only prime ramified in a sixth cyclotomic field over `ℚ`
is `3`, although `2` divides the level `6`. -/
theorem ramifiedPrimes_eq_singleton_three [IsCyclotomicExtension {6} ℚ K] :
    ramifiedPrimes K = {3} := by
  rw [ramifiedPrimes_eq_primeFactors_div_two (n := 6) rfl, Nat.prime_three.primeFactors,
    Finset.coe_singleton]

end IsCyclotomicExtension.Rat

namespace IsPrimitiveRoot

open IsCyclotomicExtension.Rat

variable {K : Type*} [Field K] [NumberField K] {p k : ℕ} [hp : Fact p.Prime]
  [IsCyclotomicExtension {p ^ (k + 1)} ℚ K] {ζ : K}

/-- **The primes above `p` in an extension of `ℚ(ζ_{p ^ (k + 1)})`.** Let `ζ` be a primitive
`p ^ (k + 1)`-th root of unity generating `K` and `L` a field containing `K`. A prime ideal
of `𝓞 L` contains `p` exactly when it lies over the prime `(ζ - 1)` of `𝓞 K`, which is the only
prime of `𝓞 K` above `p`. -/
theorem mem_primesOver_span_zeta_sub_one_iff (hζ : IsPrimitiveRoot ζ (p ^ (k + 1))) {L : Type*}
    [Field L] [Algebra K L] {P : Ideal (𝓞 L)} :
    P ∈ (Ideal.span {hζ.toInteger - 1}).primesOver (𝓞 L) ↔ P.IsPrime ∧ (p : 𝓞 L) ∈ P := by
  constructor
  · rintro ⟨hP, hPo⟩
    refine ⟨hP, ?_⟩
    simpa only [map_natCast] using (Ideal.mem_of_liesOver P (Ideal.span {hζ.toInteger - 1})
      (p : 𝓞 K)).mp (p_mem_span_zeta_sub_one p k hζ)
  · rintro ⟨hP, hpP⟩
    -- `P` lies over `p`, hence so does the prime of `𝓞 K` below it, which is therefore `(ζ - 1)`.
    have : P.LiesOver (Ideal.span {(p : ℤ)}) :=
      (TauCeti.NumberField.liesOver_span_natCast_iff hP.ne_top).mpr hpP
    exact ⟨hP, ⟨(eq_span_zeta_sub_one_of_liesOver p k K hζ (P.under (𝓞 K))).symm⟩⟩

end IsPrimitiveRoot

namespace IsCyclotomicExtension.Rat

/-- **The `p ^ n`-th cyclotomic field has exactly one prime above `p`, and it is principal**, for
every `n`, including `n = 0`, where the field is `ℚ`. For `n ≥ 1` it is generated by `ζ - 1`
(`IsPrimitiveRoot.mem_primesOver_span_zeta_sub_one_iff`). -/
theorem exists_prime_forall_natCast_mem_iff (p n : ℕ) [hp : Fact p.Prime] (K : Type*) [Field K]
    [NumberField K] [IsCyclotomicExtension {p ^ n} ℚ K] :
    ∃ π : 𝓞 K, Prime π ∧
      ∀ 𝔭 : Ideal (𝓞 K), 𝔭.IsPrime → ((p : 𝓞 K) ∈ 𝔭 ↔ 𝔭 = Ideal.span {π}) := by
  obtain _ | k := n
  · -- Here `K = ℚ`, and `p` generates a maximal ideal of `𝓞 K ≃ ℤ`.
    have : IsCyclotomicExtension {1} ℚ K := by simpa using ‹IsCyclotomicExtension {p ^ 0} ℚ K›
    have hsurj : Function.Surjective (algebraMap ℚ K) :=
      Algebra.surjective_algebraMap_iff.2 (singleton_one ℚ K).symm
    let f : ℤ ≃+* 𝓞 K := Rat.ringOfIntegersEquiv.symm.trans
      (RingOfIntegers.mapRingEquiv (RingEquiv.ofBijective _ ⟨(algebraMap ℚ K).injective, hsurj⟩))
    have hπ : Prime (p : 𝓞 K) := by
      rw [← Int.cast_natCast, ← map_intCast f]
      exact (MulEquiv.prime_iff f).2 (Nat.prime_iff_prime_int.1 hp.out)
    refine ⟨p, hπ, fun 𝔭 h𝔭 ↦ ⟨fun h ↦ ?_, fun h ↦ h ▸ Ideal.mem_span_singleton_self _⟩⟩
    have : (Ideal.span {(p : 𝓞 K)}).IsPrime := (Ideal.span_singleton_prime hπ.ne_zero).2 hπ
    exact ((this.isMaximal (by simpa using hπ.ne_zero)).eq_of_le h𝔭.ne_top
      ((Ideal.span_singleton_le_iff_mem _).2 h)).symm
  · have hζ := zeta_spec (p ^ (k + 1)) ℚ K
    have h (𝔭 : Ideal (𝓞 K)) (h𝔭 : 𝔭.IsPrime) :
        (p : 𝓞 K) ∈ 𝔭 ↔ 𝔭 = Ideal.span {hζ.toInteger - 1} :=
      ⟨fun h ↦ by
        obtain ⟨_, h⟩ := hζ.mem_primesOver_span_zeta_sub_one_iff.2 ⟨h𝔭, h⟩
        exact h.over.symm, fun h ↦ h ▸ p_mem_span_zeta_sub_one p k hζ⟩
    exact ⟨_, hζ.zeta_sub_one_prime, h⟩

/-- Two primes `P` and `Q` containing `p` of an extension `L` of the `p ^ n`-th cyclotomic field `K`
lie over the same prime of `K`. -/
theorem under_eq_under_of_natCast_mem (p n : ℕ) [Fact p.Prime] (K : Type*) [Field K]
    [NumberField K] [IsCyclotomicExtension {p ^ n} ℚ K] {L : Type*} [Field L] [Algebra K L]
    {P Q : Ideal (𝓞 L)} [P.IsPrime] [Q.IsPrime] (hP : (p : 𝓞 L) ∈ P) (hQ : (p : 𝓞 L) ∈ Q) :
    P.under (𝓞 K) = Q.under (𝓞 K) := by
  obtain ⟨π, -, h⟩ := exists_prime_forall_natCast_mem_iff p n K
  rw [(h (P.under (𝓞 K)) inferInstance).1 (by simpa [Ideal.mem_comap] using hP),
    (h (Q.under (𝓞 K)) inferInstance).1 (by simpa [Ideal.mem_comap] using hQ)]

end IsCyclotomicExtension.Rat
