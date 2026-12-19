/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.RamificationInertia.Unramified
public import Mathlib.RingTheory.ClassGroup.Basic
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Ideal.Int
public import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.RamificationInertia.Basic
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.RamificationInertia.Inert
import TauCeti.RingTheory.Ideal.Norm.AbsNorm
import TauCeti.RingTheory.Ideal.Span.Basic

/-!
# Prime ideals of rings of integers

This file records general utilities for the prime ideals of a number field above a rational
prime: packaging them as non-zero-divisors so that their classes can be taken with
`ClassGroup.mk0` or as height-one primes, counting them, and factoring an unramified rational
prime into them.

## Main results

* `NumberField.mem_nonZeroDivisors_of_prime_of_liesOver`: a prime ideal above a rational prime is
  a non-zero-divisor in the ideal monoid.
* `NumberField.exists_primeIdealFamily`: a finite set of rational primes admits a family of prime
  ideals above it, packaged for `ClassGroup.mk0`.
* `TauCeti.NumberField.heightOneSpectrumOfLiesOver`: a prime of `𝓞 K` above a rational prime,
  as a height-one prime.
* `TauCeti.NumberField.heightOneSpectrumPrimesOverFinset`: the finite set of height-one primes
  of `𝓞 K` above a rational prime `p`, with membership (`mem_heightOneSpectrumPrimesOverFinset_iff`)
  and product reindexing (`prod_primesOverFinset_eq_prod_heightOneSpectrumPrimesOverFinset`).
* `TauCeti.NumberField.eq_heightOneSpectrumOfLiesOver_of_primesOver_eq_singleton`: if a single
  prime lies above `p`, it is the only height-one prime containing `p`.
* `TauCeti.NumberField.absNorm_eq_pow_finrank_of_primesOver_eq_singleton`: an unramified prime
  that is the only prime above `p` has norm `p ^ [K : ℚ]`, so `p` is inert.
* `TauCeti.NumberField.coprime_absNorm_of_absNorm_ne`: in a quadratic field, maximal ideals with
  different norms have coprime norms.
* `TauCeti.NumberField.card_primesOverFinset_le_finrank`: at most `[K : ℚ]` primes of `𝓞 K`
  lie over a nonzero prime of `ℤ`.
* `TauCeti.NumberField.span_natCast_eq_prod_primesOverFinset`: a rational prime unramified in
  `K` generates the squarefree product of the primes of `𝓞 K` above it.
* `TauCeti.NumberField.natCast_dvd_iff_forall_mem_primesOver`: divisibility by an unramified
  rational prime is equivalent to membership in all the primes above it.
* `Ideal.under_eq_span_natCast_of_inertiaDeg_ne_zero`: if `(p)` has nonzero residue degree in
  `𝓞 K`, any ideal in an extension lying over `(p)` contracts to `(p)` in `𝓞 K`.
* `TauCeti.NumberField.isPrime_span_natCast_iff_of_eq_prod_primesOverFinset_pow`: if a rational
  prime generates a power `e` of the product of the primes above it, it stays prime iff a single
  prime lies above it and `e = 1`.
* `TauCeti.NumberField.mem_primesOverFinset_of_mem_normalizedFactors_of_absNorm_dvd_pow`: if the
  absolute norm of an ideal `I` of `𝓞 K` divides `p ^ a` for a rational prime `p`, every prime
  factor of `I` lies over `p`.
* `TauCeti.NumberField.sum_primesOverFinset_inertiaDeg_mul_count_normalizedFactors_eq`: if an ideal
  `I` of `𝓞 K` has absolute norm `p ^ a` for a rational prime `p`, `∑_{P ∣ p} f(P) · v_P(I) = a`.
-/

public section

open NumberField Ideal
open scoped NumberField nonZeroDivisors

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- An ideal lying over a rational prime is a non-zero-divisor in the ideal monoid, so it can be
passed to `ClassGroup.mk0`. -/
theorem mem_nonZeroDivisors_of_prime_of_liesOver {p : ℕ} (hp : p.Prime)
    (𝔭 : Ideal (𝓞 K)) [𝔭.LiesOver (span {(p : ℤ)})] :
    𝔭 ∈ nonZeroDivisors (Ideal (𝓞 K)) := by
  refine mem_nonZeroDivisors_of_ne_zero ?_
  rw [Ideal.zero_eq_bot]
  exact Ideal.ne_bot_of_liesOver_of_ne_bot (p := span {(p : ℤ)})
    (by rw [ne_eq, Ideal.span_singleton_eq_bot, Int.natCast_eq_zero]
        exact hp.pos.ne') 𝔭

/-- A finite set of rational primes admits a family of prime ideals above it, packaged as
non-zero-divisors so their classes can be taken with `ClassGroup.mk0`. Away from the specified
finite set the family is filled with the unit ideal. -/
theorem exists_primeIdealFamily (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    ∃ Q : (ℕ → (Ideal (𝓞 K))⁰),
      (∀ p ∈ s, (Q p : Ideal (𝓞 K)).IsPrime) ∧
        ∀ p ∈ s, (Q p : Ideal (𝓞 K)).LiesOver (span {(p : ℤ)}) := by
  classical
  have hex : ∀ p, p ∈ s → ∃ Q : (Ideal (𝓞 K))⁰,
      (Q : Ideal (𝓞 K)).IsPrime ∧ (Q : Ideal (𝓞 K)).LiesOver (span {(p : ℤ)}) := by
    intro p hp
    let _ : Fact p.Prime := ⟨hs p hp⟩
    obtain ⟨𝔭, hprime, hover⟩ :=
      (inferInstance : Nonempty ((span {(p : ℤ)} : Ideal ℤ).primesOver (𝓞 K)))
    let _ := hprime
    let _ := hover
    exact ⟨⟨𝔭, mem_nonZeroDivisors_of_prime_of_liesOver (hs p hp) 𝔭⟩, hprime, hover⟩
  choose Q hprime hover using hex
  let Q' : ℕ → (Ideal (𝓞 K))⁰ := fun p ↦ if hp : p ∈ s then Q p hp else 1
  refine ⟨Q', ?_, ?_⟩
  · intro p hp
    simpa [Q', hp] using hprime p hp
  · intro p hp
    simpa [Q', hp] using hover p hp

end NumberField

namespace TauCeti.NumberField

variable {K : Type*} [Field K] [NumberField K]

section HeightOne

variable {p : ℕ} [hp : Fact p.Prime]

open IsDedekindDomain

variable (p) in
/-- A prime of `𝓞 K` above the rational prime `p`, as a height-one prime. -/
def heightOneSpectrumOfLiesOver (𝔭 : Ideal (𝓞 K)) [𝔭.IsPrime]
    [𝔭.LiesOver (span {(p : ℤ)})] : HeightOneSpectrum (𝓞 K) :=
  ⟨𝔭, inferInstance, ne_bot_of_liesOver_of_ne_bot (p := span {(p : ℤ)})
    (by simpa using hp.out.ne_zero) 𝔭⟩

variable (p) in
@[simp]
theorem heightOneSpectrumOfLiesOver_asIdeal (𝔭 : Ideal (𝓞 K)) [𝔭.IsPrime]
    [𝔭.LiesOver (span {(p : ℤ)})] : (heightOneSpectrumOfLiesOver p 𝔭).asIdeal = 𝔭 := by
  rw [heightOneSpectrumOfLiesOver]

omit [NumberField K] in
/-- An ideal `𝔭` of `𝓞 K` different from `⊤` lies over `span {(p : ℤ)}` iff `(p : 𝓞 K) ∈ 𝔭`. -/
theorem liesOver_span_natCast_iff {𝔭 : Ideal (𝓞 K)} (h𝔭 : 𝔭 ≠ ⊤) :
    𝔭.LiesOver (span {(p : ℤ)}) ↔ (p : 𝓞 K) ∈ 𝔭 := by
  simpa using liesOver_span_iff h𝔭 (Nat.prime_iff_prime_int.mp hp.out)

omit [NumberField K] in
/-- A finite set of height-one primes containing the primes above `p` contains every height-one
prime to which `p` belongs. -/
theorem mem_of_natCast_mem_asIdeal {T : Finset (HeightOneSpectrum (𝓞 K))}
    (hT : ∀ P : HeightOneSpectrum (𝓞 K),
      P.asIdeal ∈ (span {(p : ℤ)} : Ideal ℤ).primesOver (𝓞 K) → P ∈ T)
    (P : HeightOneSpectrum (𝓞 K)) (hP : (p : 𝓞 K) ∈ P.asIdeal) : P ∈ T :=
  hT P ⟨P.isPrime, (liesOver_span_natCast_iff P.isPrime.ne_top).mpr hP⟩

/-- If `𝔭` is the only prime above `p`, it is the only height-one prime to which `p` belongs. -/
theorem eq_heightOneSpectrumOfLiesOver_of_primesOver_eq_singleton (𝔭 : Ideal (𝓞 K))
    [𝔭.IsPrime] [𝔭.LiesOver (span {(p : ℤ)})]
    (hT : (span {(p : ℤ)} : Ideal ℤ).primesOver (𝓞 K) = {𝔭})
    (P : HeightOneSpectrum (𝓞 K)) (hP : (p : 𝓞 K) ∈ P.asIdeal) :
    P = heightOneSpectrumOfLiesOver p 𝔭 :=
  Finset.mem_singleton.mp <| mem_of_natCast_mem_asIdeal (fun Q hQ ↦ by
    rw [hT, Set.mem_singleton_iff] at hQ
    exact Finset.mem_singleton.mpr (HeightOneSpectrum.ext hQ)) P hP

/-- An ideal `𝔭` of `𝓞 K` belongs to `primesOverFinset (span {(p : ℤ)}) (𝓞 K)` iff `𝔭` is
prime and `(p : 𝓞 K) ∈ 𝔭`. -/
theorem mem_primesOverFinset_span_natCast_iff {𝔭 : Ideal (𝓞 K)} :
    𝔭 ∈ primesOverFinset (span {(p : ℤ)}) (𝓞 K) ↔ 𝔭.IsPrime ∧ (p : 𝓞 K) ∈ 𝔭 := by
  rw [mem_primesOverFinset_iff (span_singleton_natCast_ne_bot hp.out.ne_zero) (𝓞 K)]
  exact and_congr_right fun h𝔭 ↦ liesOver_span_natCast_iff h𝔭.ne_top

variable (K p) in
/-- The finite set of height-one primes of `𝓞 K` lying above the rational prime `p`. -/
noncomputable def heightOneSpectrumPrimesOverFinset : Finset (HeightOneSpectrum (𝓞 K)) :=
  (primesOverFinset (span {(p : ℤ)}) (𝓞 K)).attach.map
    ⟨fun q ↦
      have hq := (mem_primesOverFinset_iff
        (span_singleton_natCast_ne_bot hp.out.ne_zero) (𝓞 K)).mp q.property
      have := hq.1
      have := hq.2
      heightOneSpectrumOfLiesOver p q.val,
    by
      intro q₁ q₂ h
      exact Subtype.ext
        (by simpa only [heightOneSpectrumOfLiesOver_asIdeal] using
          congrArg HeightOneSpectrum.asIdeal h)⟩

/-- Mapping `heightOneSpectrumPrimesOverFinset K p` by `HeightOneSpectrum.asIdeal` recovers
`primesOverFinset (span {(p : ℤ)}) (𝓞 K)`. -/
@[simp]
theorem map_asIdeal_heightOneSpectrumPrimesOverFinset :
    (heightOneSpectrumPrimesOverFinset K p).map
        ⟨HeightOneSpectrum.asIdeal, HeightOneSpectrum.asIdeal_injective⟩ =
      primesOverFinset (span {(p : ℤ)}) (𝓞 K) := by
  rw [heightOneSpectrumPrimesOverFinset, Finset.map_map]
  conv_rhs => rw [← (primesOverFinset (span {(p : ℤ)}) (𝓞 K)).attach_map_val]
  refine congrArg (fun e ↦ Finset.map e _) (Function.Embedding.ext fun q ↦ ?_)
  have hq := (mem_primesOverFinset_iff
    (span_singleton_natCast_ne_bot hp.out.ne_zero) (𝓞 K)).mp q.property
  have := hq.1
  have := hq.2
  dsimp only [Function.Embedding.trans_apply, Function.Embedding.coeFn_mk,
    Function.Embedding.subtype_apply]
  exact heightOneSpectrumOfLiesOver_asIdeal p q.val

/-- Counting primes above `p` as ideals agrees with counting them as height-one primes. -/
@[simp]
theorem card_heightOneSpectrumPrimesOverFinset_eq_ncard :
    (heightOneSpectrumPrimesOverFinset K p).card =
      ((span {(p : ℤ)}).primesOver (𝓞 K)).ncard := by
  rw [← coe_primesOverFinset (span_singleton_natCast_ne_bot hp.out.ne_zero),
    Set.ncard_coe_finset, ← map_asIdeal_heightOneSpectrumPrimesOverFinset, Finset.card_map]

/-- A height-one prime `P` belongs to `heightOneSpectrumPrimesOverFinset K p` iff
`(p : 𝓞 K) ∈ P.asIdeal`. -/
@[simp]
theorem mem_heightOneSpectrumPrimesOverFinset_iff {P : HeightOneSpectrum (𝓞 K)} :
    P ∈ heightOneSpectrumPrimesOverFinset K p ↔ (p : 𝓞 K) ∈ P.asIdeal := by
  rw [← Finset.mem_map' ⟨HeightOneSpectrum.asIdeal, HeightOneSpectrum.asIdeal_injective⟩,
    Function.Embedding.coeFn_mk, map_asIdeal_heightOneSpectrumPrimesOverFinset,
    mem_primesOverFinset_span_natCast_iff]
  exact and_iff_right P.isPrime

/-- Every member of `heightOneSpectrumPrimesOverFinset K p` lies over `span {(p : ℤ)}`. -/
theorem liesOver_of_mem_heightOneSpectrumPrimesOverFinset {P : HeightOneSpectrum (𝓞 K)}
    (hP : P ∈ heightOneSpectrumPrimesOverFinset K p) :
    P.asIdeal.LiesOver (span {(p : ℤ)}) :=
  (liesOver_span_natCast_iff P.isPrime.ne_top).mpr (mem_heightOneSpectrumPrimesOverFinset_iff.mp hP)

/-- Reindexing a product over `primesOverFinset (span {(p : ℤ)}) (𝓞 K)` to a product over
`heightOneSpectrumPrimesOverFinset K p`. -/
@[to_additive /-- Reindexing a sum over `primesOverFinset (span {(p : ℤ)}) (𝓞 K)` to a sum over
`heightOneSpectrumPrimesOverFinset K p`. -/]
theorem prod_primesOverFinset_eq_prod_heightOneSpectrumPrimesOverFinset
    {M : Type*} [CommMonoid M] (f : Ideal (𝓞 K) → M) :
    ∏ 𝔭 ∈ primesOverFinset (span {(p : ℤ)}) (𝓞 K), f 𝔭 =
      ∏ P ∈ heightOneSpectrumPrimesOverFinset K p, f P.asIdeal := by
  rw [← map_asIdeal_heightOneSpectrumPrimesOverFinset]
  simp only [Finset.prod_map, Function.Embedding.coeFn_mk]

end HeightOne

/-- **An unramified prime with a single prime above it is inert.** If `𝔭` is the only prime of
`𝓞 K` above the rational prime `p` and `e(𝔭) = 1`, the fundamental identity `∑ e f = [K : ℚ]`
gives `f(𝔭) = [K : ℚ]`, so `N(𝔭) = p ^ [K : ℚ]`. -/
theorem absNorm_eq_pow_finrank_of_primesOver_eq_singleton {p : ℕ} (𝔭 : Ideal (𝓞 K))
    (hT : (span {(p : ℤ)} : Ideal ℤ).primesOver (𝓞 K) = {𝔭}) (he : 𝔭.ramificationIdx ℤ = 1) :
    absNorm 𝔭 = p ^ Module.finrank ℚ K := by
  have h𝔭 : 𝔭 ∈ (span {(p : ℤ)} : Ideal ℤ).primesOver (𝓞 K) := hT ▸ Set.mem_singleton 𝔭
  have := h𝔭.1
  have := h𝔭.2
  rw [← pow_inertiaDeg p 𝔭, ← _root_.NumberField.RingOfIntegers.rank K,
    RamificationInertia.inertiaDeg_eq_finrank_of_ncard_primesOver_eq_one (span {(p : ℤ)}) 𝔭
      (by simp [hT]) he]

/-- **Primes of a quadratic field with different norms have coprime norms.** If `[K : ℚ] = 2`,
two maximal ideals of `𝓞 K` above the same rational prime `p` are equal or both have norm `p`:
otherwise their product divides `p 𝓞 K`, of norm `p ^ 2`. -/
theorem coprime_absNorm_of_absNorm_ne (hK : Module.finrank ℚ K = 2) {P₁ P₂ : Ideal (𝓞 K)}
    [P₁.IsMaximal] [P₂.IsMaximal] (h : absNorm P₁ ≠ absNorm P₂) :
    (absNorm P₁).Coprime (absNorm P₂) := by
  have hne : P₁ ≠ P₂ := by
    rintro rfl
    exact h rfl
  obtain ⟨p₁, n₁, hn₁, hp₁P, hp₁, hN₁⟩ := exists_prime_and_absNorm_eq_pow P₁
  obtain ⟨p₂, n₂, hn₂, hp₂P, hp₂, hN₂⟩ := exists_prime_and_absNorm_eq_pow P₂
  rw [hN₁, hN₂] at h ⊢
  obtain rfl | hp := eq_or_ne p₁ p₂
  · -- Both primes lie over `p₁`, so `p₁ 𝓞 K ≤ P₁ ⊓ P₂ = P₁ P₂` and `p₁ ^ (n₁ + n₂) ∣ p₁ ^ 2`.
    have hle : span {(p₁ : 𝓞 K)} ≤ P₁ * P₂ := by
      rw [Ideal.mul_eq_inf_of_isCoprime
        (Ideal.isCoprime_iff_sup_eq.mpr (IsMaximal.coprime_of_ne ‹_› ‹_› hne))]
      exact le_inf ((span_singleton_le_iff_mem _).mpr hp₁P)
        ((span_singleton_le_iff_mem _).mpr hp₂P)
    have hdvd := absNorm_dvd_absNorm_of_le hle
    rw [map_mul, hN₁, hN₂, ← pow_add, absNorm_span_natCast,
      _root_.NumberField.RingOfIntegers.rank, hK,
      Nat.pow_dvd_pow_iff_le_right hp₁.one_lt] at hdvd
    exact absurd (by congr 1; omega) h
  · exact Nat.Coprime.pow _ _ ((Nat.coprime_primes hp₁ hp₂).mpr hp)

/-- At most `[K : ℚ]` primes of `𝓞 K` lie over a given nonzero prime of `ℤ`, since each
contributes a positive `ramificationIdx * inertiaDeg` to the fundamental identity. -/
theorem card_primesOverFinset_le_finrank {p : Ideal ℤ} [p.IsMaximal] :
    (IsDedekindDomain.primesOverFinset p (𝓞 K)).card ≤ Module.finrank ℚ K := by
  have hp0 : p ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField ‹p.IsMaximal› Int.not_isField
  calc
    (IsDedekindDomain.primesOverFinset p (𝓞 K)).card = ∑ _q : p.primesOver (𝓞 K), 1 := by
      rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ,
        ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
        ← IsDedekindDomain.coe_primesOverFinset hp0 (𝓞 K), Set.ncard_coe_finset]
    _ ≤ ∑ q : p.primesOver (𝓞 K), q.val.ramificationIdx ℤ * q.val.inertiaDeg ℤ :=
      Finset.sum_le_sum fun q _ => Nat.one_le_iff_ne_zero.mpr
        (Nat.mul_ne_zero (Ideal.ramificationIdx_pos ℤ q.val).ne'
          (Ideal.inertiaDeg_pos q.val ℤ).ne')
    _ = Module.finrank ℤ (𝓞 K) := Ideal.sum_ramification_inertia_eq_finrank p (𝓞 K)
    _ = Module.finrank ℚ K := _root_.NumberField.RingOfIntegers.rank K

/-- At most `[K : ℚ]` height-one primes lie above a rational prime. -/
theorem card_heightOneSpectrumPrimesOverFinset_le_finrank {p : ℕ} [Fact p.Prime] :
    (heightOneSpectrumPrimesOverFinset K p).card ≤ Module.finrank ℚ K := by
  have hcard := congrArg Finset.card (map_asIdeal_heightOneSpectrumPrimesOverFinset (K := K)
    (p := p))
  rw [Finset.card_map] at hcard
  exact hcard.trans_le card_primesOverFinset_le_finrank

/-- **An unramified rational prime is the product of the primes above it.** If every prime `P` of
`𝓞 K` above the rational prime `p` is unramified, then `p` generates the squarefree product of
those primes: each occurs with ramification index one. -/
theorem span_natCast_eq_prod_primesOverFinset {p : ℕ} [Fact p.Prime]
    (hun : ∀ P : Ideal (𝓞 K), ∀ [P.IsPrime] [P.LiesOver (span {(p : ℤ)})],
      Algebra.IsUnramifiedAt (𝓞 ℚ) P) :
    span {(p : 𝓞 K)}
      = ∏ P ∈ IsDedekindDomain.primesOverFinset (span {(p : ℤ)}) (𝓞 K), P := by
  have hp0 : (span {(p : ℤ)} : Ideal ℤ) ≠ ⊥ := by
    have hpne : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    simpa [Ideal.span_singleton_eq_bot] using hpne
  have hfinset : IsDedekindDomain.primesOverFinset (span {(p : ℤ)}) (𝓞 K)
      = ((span {(p : ℤ)}).primesOver (𝓞 K)).toFinset :=
    Finset.coe_injective (by
      rw [IsDedekindDomain.coe_primesOverFinset hp0, Set.coe_toFinset])
  have hmap : Ideal.map (algebraMap ℤ (𝓞 K)) (span {(p : ℤ)}) = span {(p : 𝓞 K)} := by
    rw [Ideal.map_span]
    simp
  rw [← hmap, Ideal.map_algebraMap_eq_finsetProd_pow hp0, hfinset]
  refine Finset.prod_congr rfl fun P hP => ?_
  -- Membership in `primesOver` carries the two instances the ramification index needs.
  obtain ⟨hPprime, hPover⟩ := Set.mem_toFinset.mp hP
  have := hPprime
  have := hPover
  have := hun P
  rw [← Ideal.ramificationIdx_ringOfIntegers_rat_eq_int P,
    Ideal.ramificationIdx_eq_one_of_isUnramifiedAt, pow_one]

/-- At an unramified rational prime, an algebraic integer is divisible by `p` if and only if
it belongs to every prime above `p`. -/
theorem natCast_dvd_iff_forall_mem_primesOver {p : ℕ} [Fact p.Prime]
    (hun : ∀ (Q : Ideal (𝓞 K)) [Q.IsPrime] [Q.LiesOver (span {(p : ℤ)})],
      Algebra.IsUnramifiedAt (𝓞 ℚ) Q) (x : 𝓞 K) :
    (p : 𝓞 K) ∣ x ↔ ∀ Q ∈ (span {(p : ℤ)}).primesOver (𝓞 K), x ∈ Q := by
  have hp0 : (span {(p : ℤ)} : Ideal ℤ) ≠ ⊥ := by
    simpa using (Fact.out : p.Prime).ne_zero
  have hmem {Q : Ideal (𝓞 K)} := IsDedekindDomain.mem_primesOverFinset_iff hp0 (𝓞 K) (P := Q)
  rw [← mem_span_singleton, span_natCast_eq_prod_primesOverFinset hun,
    prod_eq_iInf_of_pairwise_isCoprime (J := fun Q ↦ Q)]
  · simp only [mem_iInf, hmem]
  · intro I hI J hJ hne
    obtain ⟨hIp, hIo⟩ := hmem.mp hI
    obtain ⟨hJp, hJo⟩ := hmem.mp hJ
    exact (heightOneSpectrumOfLiesOver p I).isCoprime_of_ne (heightOneSpectrumOfLiesOver p J)
      (fun h ↦ hne (congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal h))

/-- If the principal ideal `(p)` has nonzero residue degree over `ℤ` in `𝓞 K`, then every
ideal `Q` in an extension lying over `(p)` in `ℤ` contracts to `(p)` in `𝓞 K`. -/
theorem _root_.Ideal.under_eq_span_natCast_of_inertiaDeg_ne_zero {E : Type*} [Field E]
    [Algebra K E] {p : ℕ} (Q : Ideal (𝓞 E)) [Q.LiesOver (span {(p : ℤ)})]
    (hf : (span {(p : 𝓞 K)}).inertiaDeg ℤ ≠ 0) :
    Q.under (𝓞 K) = span {(p : 𝓞 K)} := by
  obtain rfl | hp := eq_or_ne p 0
  · have : Q.LiesOver (⊥ : Ideal ℤ) := by simpa using ‹Q.LiesOver (span {(↑(0 : ℕ) : ℤ)})›
    simp [Q.eq_bot_of_liesOver_bot ℤ, Ideal.under_bot]
  have hprime : (span {(p : 𝓞 K)}).IsPrime := by
    by_contra h
    exact hf (inertiaDeg_of_not_isPrime _ _ h)
  have hmax := hprime.isMaximal (by simpa using hp)
  have hQ : (Q.under (𝓞 K)).LiesOver (span {(p : ℤ)}) := LiesOver.tower_bot Q _ _
  have hne : Q.under (𝓞 K) ≠ ⊤ := by
    intro htop
    have hover := hQ.over
    rw [htop, under_top] at hover
    have hmap := congrArg (Ideal.map (algebraMap ℤ (𝓞 K))) hover
    exact hprime.ne_top (by
      simpa only [map_span, Set.image_singleton, map_natCast, Ideal.map_top] using hmap)
  refine (hmax.eq_of_le hne ?_).symm
  rw [span_singleton_le_iff_mem, mem_under, map_natCast]
  simpa using (mem_of_liesOver Q (span {(p : ℤ)}) (p : ℤ)).mp (mem_span_singleton_self _)

/-- **Primes above distinct rational primes are distinct.** The finsets of primes of `𝓞 K` lying
over two distinct rational primes are disjoint, since a prime lies over exactly one of them. -/
theorem disjoint_primesOverFinset_natCast {q₁ q₂ : ℕ} (h₁ : q₁.Prime) (h₂ : q₂.Prime)
    (hne : q₁ ≠ q₂) :
    Disjoint (IsDedekindDomain.primesOverFinset (span {(q₁ : ℤ)}) (𝓞 K))
      (IsDedekindDomain.primesOverFinset (span {(q₂ : ℤ)}) (𝓞 K)) := by
  have := Fact.mk h₁
  have := Fact.mk h₂
  have hq₁ : (span {(q₁ : ℤ)} : Ideal ℤ) ≠ ⊥ := by
    simpa [Ideal.span_singleton_eq_bot] using h₁.ne_zero
  have hq₂ : (span {(q₂ : ℤ)} : Ideal ℤ) ≠ ⊥ := by
    simpa [Ideal.span_singleton_eq_bot] using h₂.ne_zero
  refine Finset.disjoint_left.2 fun P hP₁ hP₂ => ?_
  have hunder₁ := ((IsDedekindDomain.mem_primesOverFinset_iff hq₁ (𝓞 K)).mp hP₁).2.over
  have hunder₂ := ((IsDedekindDomain.mem_primesOverFinset_iff hq₂ (𝓞 K)).mp hP₂).2.over
  have hassoc : Associated (q₁ : ℤ) (q₂ : ℤ) :=
    Ideal.span_singleton_eq_span_singleton.1 (hunder₁.trans hunder₂.symm)
  exact hne (by simpa using Int.associated_iff_natAbs.1 hassoc)

/-- A prime of `𝓞 K` belongs to the union of the sets of primes above the members of `T` iff it is
prime and lies over `(q)` for some `q ∈ T`. -/
theorem mem_biUnion_primesOverFinset_iff {T : Finset ℕ} (hT : ∀ q ∈ T, q.Prime)
    {P : Ideal (𝓞 K)} :
    P ∈ T.biUnion (fun q => IsDedekindDomain.primesOverFinset (span {(q : ℤ)}) (𝓞 K)) ↔
      ∃ q ∈ T, P.IsPrime ∧ P.LiesOver (span {(q : ℤ)}) := by
  classical
  rw [Finset.mem_biUnion]
  have hq0 : ∀ q ∈ T, (span {(q : ℤ)} : Ideal ℤ) ≠ ⊥ := fun q hq => by
    simpa [Ideal.span_singleton_eq_bot] using (hT q hq).ne_zero
  refine ⟨fun ⟨q, hq, hP⟩ => ⟨q, hq, ?_⟩, fun ⟨q, hq, hP⟩ => ⟨q, hq, ?_⟩⟩
  · have := Fact.mk (hT q hq)
    exact (IsDedekindDomain.mem_primesOverFinset_iff (hq0 q hq) (𝓞 K)).mp hP
  · have := Fact.mk (hT q hq)
    exact (IsDedekindDomain.mem_primesOverFinset_iff (hq0 q hq) (𝓞 K)).mpr hP

/-- **The primes above a finite set of rational primes count by the sum.** The union over `q ∈ T`
of the primes of `𝓞 K` above `q` has as many members as the sum of the numbers of primes above
the individual `q`. -/
theorem card_biUnion_primesOverFinset {T : Finset ℕ} (hT : ∀ q ∈ T, q.Prime) :
    (T.biUnion (fun q => IsDedekindDomain.primesOverFinset (span {(q : ℤ)}) (𝓞 K))).card
      = ∑ q ∈ T, ((span {(q : ℤ)}).primesOver (𝓞 K)).ncard := by
  classical
  rw [Finset.card_biUnion (fun q₁ hq₁ q₂ hq₂ h =>
    disjoint_primesOverFinset_natCast (hT q₁ hq₁) (hT q₂ hq₂) h)]
  refine Finset.sum_congr rfl fun q hq => ?_
  have := Fact.mk (hT q hq)
  have hq0 : (span {(q : ℤ)} : Ideal ℤ) ≠ ⊥ := by
    simpa [Ideal.span_singleton_eq_bot] using (hT q hq).ne_zero
  rw [← IsDedekindDomain.coe_primesOverFinset hq0 (𝓞 K), Set.ncard_coe_finset]

/-- **A squarefree product of unramified rational primes is the product of the primes above
them.** If every prime of `𝓞 K` above a member of the finite set `T` of rational primes is
unramified, then the product of the members of `T` generates the product of all the primes above
them. -/
theorem prod_biUnion_primesOverFinset_eq_span_prod {T : Finset ℕ} (hT : ∀ q ∈ T, q.Prime)
    (hun : ∀ q ∈ T, ∀ P : Ideal (𝓞 K), ∀ [P.IsPrime] [P.LiesOver (span {(q : ℤ)})],
      Algebra.IsUnramifiedAt (𝓞 ℚ) P) :
    ∏ P ∈ T.biUnion (fun q => IsDedekindDomain.primesOverFinset (span {(q : ℤ)}) (𝓞 K)), P
      = span {((∏ q ∈ T, q : ℕ) : 𝓞 K)} := by
  classical
  rw [Finset.prod_biUnion (fun q₁ hq₁ q₂ hq₂ h =>
    disjoint_primesOverFinset_natCast (hT q₁ hq₁) (hT q₂ hq₂) h)]
  have hfactor : ∀ q ∈ T,
      ∏ P ∈ IsDedekindDomain.primesOverFinset (span {(q : ℤ)}) (𝓞 K), P = span {(q : 𝓞 K)} :=
    fun q hq => by
      have := Fact.mk (hT q hq)
      exact (span_natCast_eq_prod_primesOverFinset (hun q hq)).symm
  rw [Finset.prod_congr rfl hfactor, Ideal.prod_span_singleton]
  push_cast
  rfl

/-- **When a rational prime stays prime.** If `p 𝓞 K` is the product of the primes above the
rational prime `p` raised to a common power `e`, then `p 𝓞 K` is prime iff a single prime lies
above `p` and `e = 1`. -/
theorem isPrime_span_natCast_iff_of_eq_prod_primesOverFinset_pow {p e : ℕ}
    [hp : Fact p.Prime] (hfac : span {(p : 𝓞 K)} =
      (∏ P ∈ IsDedekindDomain.primesOverFinset (span {(p : ℤ)}) (𝓞 K), P) ^ e) :
    (span {(p : 𝓞 K)}).IsPrime ↔ (primesOver (span {(p : ℤ)}) (𝓞 K)).ncard = 1 ∧ e = 1 := by
  classical
  have hp0 : (span {(p : ℤ)} : Ideal ℤ) ≠ ⊥ := by
    simpa [Ideal.span_singleton_eq_bot] using hp.out.ne_zero
  have hmap : Ideal.map (algebraMap ℤ (𝓞 K)) (span {(p : ℤ)}) = span {(p : 𝓞 K)} := by
    simp [Ideal.map_span]
  have hI0 : span {(p : 𝓞 K)} ≠ ⊥ := hmap ▸ Ideal.map_ne_bot_of_ne_bot hp0
  have hcoe := IsDedekindDomain.coe_primesOverFinset hp0 (𝓞 K)
  constructor
  · intro hI
    have hmax := hI.isMaximal hI0
    -- Every prime above `p` contains `p 𝓞 K`, which is maximal, so equals it.
    have hall : ∀ Q ∈ IsDedekindDomain.primesOverFinset (span {(p : ℤ)}) (𝓞 K),
        Q = span {(p : 𝓞 K)} := by
      intro Q hQ
      rw [← Finset.mem_coe, hcoe] at hQ
      obtain ⟨hQp, hQo⟩ := hQ
      refine (hmax.eq_of_le hQp.ne_top ?_).symm
      rw [← hmap, Ideal.map_le_iff_le_comap, (liesOver_iff Q _).mp hQo]
    obtain ⟨Q, hQ⟩ : (IsDedekindDomain.primesOverFinset (span {(p : ℤ)}) (𝓞 K)).Nonempty := by
      rw [← Finset.coe_nonempty, hcoe, ← Set.nonempty_coe_sort]
      infer_instance
    have hS : IsDedekindDomain.primesOverFinset (span {(p : ℤ)}) (𝓞 K) =
        {span {(p : 𝓞 K)}} :=
      Finset.eq_singleton_iff_unique_mem.2 ⟨hall Q hQ ▸ hQ, hall⟩
    refine ⟨?_, ?_⟩
    · rw [← hcoe, hS, Finset.coe_singleton, Set.ncard_singleton]
    · rw [hS, Finset.prod_singleton] at hfac
      exact ((span {(p : 𝓞 K)}).pow_right_strictAnti hI0 hI.ne_top).injective
        (hfac.symm.trans (pow_one _).symm)
  · rintro ⟨hg, rfl⟩
    obtain ⟨Q, hQ⟩ := Set.ncard_eq_one.mp hg
    have hS : IsDedekindDomain.primesOverFinset (span {(p : ℤ)}) (𝓞 K) = {Q} :=
      Finset.coe_injective (by rw [hcoe, hQ, Finset.coe_singleton])
    have hQmem : Q ∈ primesOver (span {(p : ℤ)}) (𝓞 K) := hQ ▸ Set.mem_singleton Q
    rw [hfac, hS, Finset.prod_singleton, pow_one]
    exact hQmem.1

/-- If the absolute norm of an ideal `I` of `𝓞 K` divides a power `p ^ a` of a rational prime `p`,
then every prime factor `Q` of `I` lies over `p`. -/
theorem mem_primesOverFinset_of_mem_normalizedFactors_of_absNorm_dvd_pow {p a : ℕ}
    (hp : p.Prime) {I Q : Ideal (𝓞 K)} (hI : absNorm I ∣ p ^ a)
    (hQ : Q ∈ UniqueFactorizationMonoid.normalizedFactors I) :
    Q ∈ IsDedekindDomain.primesOverFinset (span {(p : ℤ)}) (𝓞 K) := by
  obtain ⟨q, hq, hQq⟩ := exists_mem_primesOverFinset_of_mem_normalizedFactors hQ
  have hqp : q = p :=
    (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hq) hp).mp
      ((Nat.prime_of_mem_primeFactors hq).dvd_of_dvd_pow
        ((Nat.dvd_of_mem_primeFactors hq).trans hI))
  rwa [← hqp]

/-- If an ideal `I` of `𝓞 K` has prime-power absolute norm `p ^ a` for a rational prime `p`, then
the residue-degree-weighted multiplicity sum over the primes of `𝓞 K` above `p` equals `a`:
`∑_{P ∣ p} f(P) · v_P(I) = a`. -/
theorem sum_primesOverFinset_inertiaDeg_mul_count_normalizedFactors_eq {p a : ℕ}
    (hp : p.Prime) {I : Ideal (𝓞 K)} (hI : absNorm I = p ^ a) :
    ∑ P ∈ IsDedekindDomain.primesOverFinset (span {(p : ℤ)}) (𝓞 K),
      P.inertiaDeg ℤ * (UniqueFactorizationMonoid.normalizedFactors I).count P = a := by
  have : Fact p.Prime := ⟨hp⟩
  have hI0 : I ≠ ⊥ := fun h ↦ pow_ne_zero a hp.ne_zero (hI.symm.trans (by simp [h]))
  have hp0 : span {(p : ℤ)} ≠ ⊥ := by simpa using hp.ne_zero
  have hnorm_prod : absNorm I =
      ∏ P ∈ IsDedekindDomain.primesOverFinset (span {(p : ℤ)}) (𝓞 K),
        absNorm P ^ (UniqueFactorizationMonoid.normalizedFactors I).count P := by
    classical
    conv_lhs => rw [← Ideal.prod_normalizedFactors_eq_self hI0]
    rw [Finset.prod_multiset_count_of_subset (UniqueFactorizationMonoid.normalizedFactors I)
      (IsDedekindDomain.primesOverFinset (span {(p : ℤ)}) (𝓞 K))
      (fun Q hQ ↦ mem_primesOverFinset_of_mem_normalizedFactors_of_absNorm_dvd_pow hp hI.dvd
        (Multiset.mem_toFinset.mp hQ)), map_prod]
    exact Finset.prod_congr rfl fun P _ ↦ map_pow _ _ _
  have hpow : p ^ a = p ^ ∑ P ∈ IsDedekindDomain.primesOverFinset (span {(p : ℤ)}) (𝓞 K),
      P.inertiaDeg ℤ * (UniqueFactorizationMonoid.normalizedFactors I).count P := by
    rw [← hI, hnorm_prod, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun P hP ↦ ?_
    obtain ⟨hPprime, hPover⟩ := (IsDedekindDomain.mem_primesOverFinset_iff hp0 _).mp hP
    have : P.IsMaximal := hPprime.isMaximal (ne_bot_of_liesOver_of_ne_bot hp0 P)
    rw [← pow_inertiaDeg p P, ← pow_mul]
  exact (Nat.pow_right_injective hp.two_le hpow).symm

end TauCeti.NumberField

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- Over every rational prime `p` there is a nonzero prime ideal of `𝓞 K`. -/
theorem exists_prime_ne_zero_liesOver (p : ℕ) (hp : p.Prime) :
    ∃ P : Ideal (𝓞 K), P.IsPrime ∧ P ≠ 0 ∧ P.LiesOver (span {(p : ℤ)}) := by
  have _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨⟨P, hPprime, hPover⟩⟩ :=
    (inferInstance : Nonempty ((span {(p : ℤ)}).primesOver (𝓞 K)))
  refine ⟨P, hPprime, ?_, hPover⟩
  rw [Ideal.zero_eq_bot]
  exact Ideal.ne_bot_of_liesOver_of_ne_bot (p := span {(p : ℤ)}) (by simpa using hp.ne_zero) P

/-- The classes of the nonzero prime ideals of `𝓞 K` above a rational prime `p` lie in a finite set
of at most `[K : ℚ]` classes. -/
theorem exists_finset_card_le_finrank_mk0_mem (p : ℕ) (hp : p.Prime) :
    ∃ F : Finset (ClassGroup (𝓞 K)), F.card ≤ Module.finrank ℚ K ∧
      ∀ I : (Ideal (𝓞 K))⁰, I.val.IsPrime → I.val.LiesOver (span {(p : ℤ)}) →
        ClassGroup.mk0 I ∈ F := by
  classical
  have _ : Fact p.Prime := ⟨hp⟩
  have hpne : (span {(p : ℤ)} : Ideal ℤ) ≠ ⊥ := by simpa using hp.ne_zero
  let primes : Finset (Ideal (𝓞 K)) := IsDedekindDomain.primesOverFinset (span {(p : ℤ)}) (𝓞 K)
  let classOf : {P // P ∈ primes} → ClassGroup (𝓞 K) := fun P =>
    ClassGroup.mk0 ⟨P.val, by
      have hdata := (IsDedekindDomain.mem_primesOverFinset_iff hpne (𝓞 K)).mp P.property
      let _ : P.val.LiesOver (span {(p : ℤ)}) := hdata.2
      exact mem_nonZeroDivisors_of_prime_of_liesOver hp P.val⟩
  refine ⟨primes.attach.image classOf, ?_, fun I hprime hover => ?_⟩
  · calc
      (primes.attach.image classOf).card ≤ primes.attach.card := Finset.card_image_le
      _ = primes.card := Finset.card_attach
      _ ≤ Module.finrank ℚ K := TauCeti.NumberField.card_primesOverFinset_le_finrank (K := K)
  · have hmem : I.val ∈ primes := by
      rw [IsDedekindDomain.mem_primesOverFinset_iff hpne]
      exact ⟨hprime, hover⟩
    exact Finset.mem_image.mpr ⟨⟨I.val, hmem⟩, Finset.mem_attach _ _, rfl⟩

end NumberField
