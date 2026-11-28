/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Trivial
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.RamificationInertia.Inertia
import TauCeti.NumberTheory.ArithmeticFunction.DivisorBounds
import TauCeti.NumberTheory.NumberField.PrimeIdeal

/-!
# The number of ideals of a given norm

In a number field `K` of degree `d = [K : ℚ]`, the number `dedekindZetaCoeff K n` of integral
ideals of `𝓞 K` of absolute norm `n` is at most `d ^ Ω n`, where `Ω n` counts the prime factors of
`n` with multiplicity; for `n ≠ 0` this is at most `n ^ log₂ d`. The same bound holds for the
finset `normFiber K n` of nonzero ideals of norm `n`, which for `n ≠ 0` has
`dedekindZetaCoeff K n` members (`TauCeti.card_normFiber_eq_dedekindZetaCoeff`).

The proof is an induction on `n`. For `n ≥ 2` let `p` be a prime factor of `n`. An ideal of norm
`n` has a prime factor `P` above `p` (Mathlib's `Ideal.exists_isMaximal_dvd_of_dvd_absNorm'`), so
it is `P * J` with `absNorm P * absNorm J = n`. There are at most `d` primes above `p`
(`TauCeti.NumberField.card_primesOverFinset_le_finrank`), and `absNorm P` is a power `p ^ f` with
`f ≥ 1`, so `Ω (absNorm J) ≤ Ω n - 1`; hence the count is at most `d · d ^ (Ω n - 1)`. The power
form follows from `ArithmeticFunction.pow_cardFactors_le_rpow_logb`, that is, from
`2 ^ Ω n ≤ n`.

The bound `d ^ Ω n` is not `O(n ^ ε)`: at `n = 2 ^ k` it is `n ^ log₂ d`. A finer count gives
`dedekindZetaCoeff K n ≤ τ(n) ^ d` for `n ≠ 0`, where `τ(n)` is the number of divisors of `n`. By
unique factorization an ideal `I` of norm `n` is determined by the multiplicities in `I` of the
prime ideals over the prime factors `p` of `n`; there are at most `d` primes over each `p`, and
the multiplicity of a prime over `p` is at most the exponent of `p` in `n`. Hence the count is at
most `∏_{p ∣ n} (v_p(n) + 1) ^ d = τ(n) ^ d`. With the divisor bound `τ(n) = O(n ^ (ε / d))` this
is `O(n ^ ε)` with a constant depending only on `d` and `ε`, not on the field, and summing over
`n ≤ X` bounds the number of ideals of norm at most `X` by `O(X ^ (1 + ε))`.

## Main results

* `TauCeti.dedekindZetaCoeff_le_finrank_pow_cardFactors`: `dedekindZetaCoeff K n ≤ d ^ Ω n`
  for every `n : ℕ`.
* `TauCeti.card_normFiber_le_finrank_pow_cardFactors`: `(normFiber K n).card ≤ d ^ Ω n` for every
  `n : ℕ`.
* `TauCeti.dedekindZetaCoeff_le_rpow_logb_finrank`: for `n ≠ 0`,
  `dedekindZetaCoeff K n ≤ n ^ log₂ d`, with the real exponent `Real.logb 2 d`.

* `TauCeti.dedekindZetaCoeff_le_card_divisors_pow`,
  `TauCeti.card_normFiber_le_card_divisors_pow`: `dedekindZetaCoeff K n ≤ τ(n) ^ d` for `n ≠ 0`,
  and the same for the norm fibre.
* `TauCeti.exists_dedekindZetaCoeff_le_mul_rpow`: for each `d` and `ε > 0` there is `C` with
  `dedekindZetaCoeff K n ≤ C n ^ ε` for every number field `K` of degree `d` and every `n ≥ 1`.
* `TauCeti.exists_sum_Icc_dedekindZetaCoeff_le_mul_rpow`: with the same uniformity, the number of
  nonzero ideals of norm at most `X ≥ 0` is at most `C X ^ (1 + ε)`.
* `TauCeti.exists_mem_primesOverFinset_of_mem_normalizedFactors`,
  `TauCeti.count_normalizedFactors_le_factorization`: a prime factor of an ideal `I` lies over a
  prime factor `p` of the norm of `I`, with multiplicity at most the exponent of `p` in the norm.

These bounds on a single norm fibre complement `NumberField.card_ideal_absNorm_le` (in
`TauCeti/NumberTheory/EffectiveBounds/IdealCount/Basic.lean`), which bounds the number of ideals
of norm at most `X`, and `TauCeti.card_normFiber_isBigO`, the non-explicit linear bound on a fibre.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter I, Proposition 8.2: the fundamental identity
  `∑ eᵢ fᵢ = d`, which bounds the number of primes above a rational prime by `d`.
-/

public section

open Module Ideal ArithmeticFunction
open scoped NumberField ArithmeticFunction.Omega

namespace TauCeti

variable {K : Type*} [Field K] [NumberField K]

/-- At most one ideal has absolute norm `0` (namely `⊥`), and at most one has norm `1` (`⊤`). -/
private theorem ncard_setOf_absNorm_eq_le_one {n : ℕ} (hn : n ≤ 1) :
    {I : Ideal (𝓞 K) | absNorm I = n}.ncard ≤ 1 := by
  refine (Set.ncard_le_one (Ring.HasFiniteQuotients.finite_absNorm_eq n)).mpr fun I hI J hJ ↦ ?_
  interval_cases n <;> simp_all [absNorm_eq_zero_iff, absNorm_eq_one_iff]

/-- Every ideal of norm `n` is `P * J` for a prime `P` above a prime `p ∣ n`, so the ideals of norm
`n` number at most the sum over such `P` of the number of `J` with `absNorm P * absNorm J = n`. -/
private theorem ncard_setOf_absNorm_eq_le_sum {p n : ℕ} (hp : p.Prime) (hpn : p ∣ n) :
    {I : Ideal (𝓞 K) | absNorm I = n}.ncard ≤
      ∑ P ∈ IsDedekindDomain.primesOverFinset (span {(p : ℤ)}) (𝓞 K),
        {J : Ideal (𝓞 K) | absNorm P * absNorm J = n}.ncard := by
  have hp0 : span {(p : ℤ)} ≠ ⊥ := by simpa using hp.ne_zero
  have : Fact p.Prime := ⟨hp⟩
  have hsub : {I : Ideal (𝓞 K) | absNorm I = n} ⊆
      ⋃ P ∈ IsDedekindDomain.primesOverFinset (span {(p : ℤ)}) (𝓞 K),
        (P * ·) '' {J : Ideal (𝓞 K) | absNorm P * absNorm J = n} := by
    intro I hI
    simp only [Set.mem_ofPred_eq] at hI
    obtain ⟨P, hPmax, hPp, J, rfl⟩ := exists_isMaximal_dvd_of_dvd_absNorm' hp I (by rwa [hI])
    have hP : P ∈ IsDedekindDomain.primesOverFinset (span {(p : ℤ)}) (𝓞 K) :=
      (IsDedekindDomain.mem_primesOverFinset_iff hp0 _).mpr ⟨hPmax.isPrime, ⟨hPp.symm⟩⟩
    exact Set.mem_biUnion hP ⟨J, by simpa [map_mul] using hI, rfl⟩
  have hfin : (⋃ P ∈ IsDedekindDomain.primesOverFinset (span {(p : ℤ)}) (𝓞 K),
      (P * ·) '' {J : Ideal (𝓞 K) | absNorm P * absNorm J = n}).Finite :=
    (Ring.HasFiniteQuotients.finite_absNorm_eq n).subset <| by
      simp only [Set.iUnion_subset_iff, Set.image_subset_iff]
      exact fun P _ J hJ ↦ by simpa [map_mul] using hJ
  refine (Set.ncard_le_ncard hsub hfin).trans ((Finset.set_ncard_biUnion_le _ _).trans ?_)
  refine Finset.sum_le_sum fun P hP ↦ (Set.ncard_image_of_injective _ ?_).le
  obtain ⟨_, _⟩ := (IsDedekindDomain.mem_primesOverFinset_iff hp0 _).mp hP
  exact mul_right_injective₀ (ne_bot_of_liesOver_of_ne_bot hp0 P)

/-- The ideals of `𝓞 K` of absolute norm `n` number at most `[K : ℚ] ^ Ω n`. -/
private theorem ncard_setOf_absNorm_eq_le (n : ℕ) :
    {I : Ideal (𝓞 K) | absNorm I = n}.ncard ≤ finrank ℚ K ^ Ω n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases le_or_gt n 1 with hn | hn
  · rw [cardFactors_eq_zero_iff_eq_zero_or_one.mpr (by omega), pow_zero]
    exact ncard_setOf_absNorm_eq_le_one hn
  -- For `1 < a`, the ideals `J` with `a * absNorm J = n` number at most `[K : ℚ] ^ (Ω n - 1)`.
  have hstep (a : ℕ) (ha : 1 < a) :
      {J : Ideal (𝓞 K) | a * absNorm J = n}.ncard ≤ finrank ℚ K ^ (Ω n - 1) := by
    by_cases hdvd : a ∣ n
    · obtain ⟨k, hk⟩ := hdvd
      have hk0 : k ≠ 0 := by rintro rfl; omega
      have hset : {J : Ideal (𝓞 K) | a * absNorm J = n} = {J | absNorm J = k} := by
        simp [hk, mul_right_inj' (by omega : a ≠ 0)]
      rw [hset]
      refine (ih k (hk ▸ lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hk0) ha)).trans
        (pow_le_pow_right₀ Module.finrank_pos ?_)
      have := cardFactors_pos_iff_one_lt.mpr ha
      rw [hk, cardFactors_mul (by omega) hk0]
      omega
    · have hempty : {J : Ideal (𝓞 K) | a * absNorm J = n} = ∅ :=
        Set.eq_empty_of_forall_notMem fun J hJ ↦ hdvd (Dvd.intro _ hJ)
      simp [hempty]
  have hp := Nat.minFac_prime hn.ne'
  have : Fact n.minFac.Prime := ⟨hp⟩
  have hp0 : span {(n.minFac : ℤ)} ≠ ⊥ := by simpa using hp.ne_zero
  refine (ncard_setOf_absNorm_eq_le_sum hp (Nat.minFac_dvd n)).trans ?_
  calc _ ≤ ∑ _P ∈ IsDedekindDomain.primesOverFinset (span {(n.minFac : ℤ)}) (𝓞 K),
        finrank ℚ K ^ (Ω n - 1) := by
        refine Finset.sum_le_sum fun P hP ↦ hstep _ ?_
        obtain ⟨_, _⟩ := (IsDedekindDomain.mem_primesOverFinset_iff hp0 _).mp hP
        rw [← pow_inertiaDeg n.minFac P]
        exact Nat.one_lt_pow (inertiaDeg_pos P ℤ).ne' hp.one_lt
    _ ≤ finrank ℚ K * finrank ℚ K ^ (Ω n - 1) := by
        rw [Finset.sum_const, smul_eq_mul]
        gcongr
        exact NumberField.card_primesOverFinset_le_finrank
    _ = finrank ℚ K ^ Ω n := by
        rw [← pow_succ', Nat.sub_add_cancel (cardFactors_pos_iff_one_lt.mpr hn)]

/-- **The number of ideals of a given norm.** In a number field `K` of degree `d = [K : ℚ]`, the
number `dedekindZetaCoeff K n` of integral ideals of `𝓞 K` of absolute norm `n` is at most
`d ^ Ω n`, where `Ω n` is the number of prime factors of `n` counted with multiplicity. At `n = 0`
both sides are `1`. For `n ≠ 0` the count is `(normFiber K n).card`
(`card_normFiber_eq_dedekindZetaCoeff`); that form is `card_normFiber_le_finrank_pow_cardFactors`.
-/
theorem dedekindZetaCoeff_le_finrank_pow_cardFactors (n : ℕ) :
    dedekindZetaCoeff K n ≤ finrank ℚ K ^ Ω n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [← card_normFiber_eq_dedekindZetaCoeff K hn, ← Set.ncard_coe_finset]
  refine (Set.ncard_le_ncard_of_injOn Subtype.val (fun I hI ↦ ?_) Subtype.val_injective.injOn
    (Ring.HasFiniteQuotients.finite_absNorm_eq n)).trans (ncard_setOf_absNorm_eq_le n)
  simpa using hI

/-- **The number of nonzero ideals of a given norm.** In a number field `K` of degree
`d = [K : ℚ]`, the norm fibre `normFiber K n` of nonzero integral ideals of absolute norm `n` has
at most `d ^ Ω n` members. For `n ≠ 0` this is `dedekindZetaCoeff_le_finrank_pow_cardFactors`
through `card_normFiber_eq_dedekindZetaCoeff`; the fibre at `0` is empty. -/
theorem card_normFiber_le_finrank_pow_cardFactors (n : ℕ) :
    (normFiber K n).card ≤ finrank ℚ K ^ Ω n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [normFiber_zero]
  rw [card_normFiber_eq_dedekindZetaCoeff K hn]
  exact dedekindZetaCoeff_le_finrank_pow_cardFactors n

/-- **The number of ideals of a given norm, power form.** In a number field `K` of degree
`d = [K : ℚ]`, for `n ≠ 0` the number `dedekindZetaCoeff K n` of integral ideals of `𝓞 K` of
absolute norm `n` is at most `n ^ log₂ d`, a real power with exponent `Real.logb 2 d`. -/
theorem dedekindZetaCoeff_le_rpow_logb_finrank {n : ℕ} (hn : n ≠ 0) :
    (dedekindZetaCoeff K n : ℝ) ≤ (n : ℝ) ^ Real.logb 2 (finrank ℚ K) :=
  calc (dedekindZetaCoeff K n : ℝ) ≤ (finrank ℚ K : ℝ) ^ Ω n := by
        exact_mod_cast dedekindZetaCoeff_le_finrank_pow_cardFactors n
    _ ≤ (n : ℝ) ^ Real.logb 2 (finrank ℚ K) :=
        pow_cardFactors_le_rpow_logb (by exact_mod_cast Module.finrank_pos) hn

/-! ### The finer bound by a power of the divisor function -/

open IsDedekindDomain UniqueFactorizationMonoid Finset in
/-- A prime factor `P` of an ideal `I` lies over a prime factor `p` of the norm of `I`: the norm
of `P` divides the norm of `I` and belongs to `P`, so some prime factor of it does. -/
theorem exists_mem_primesOverFinset_of_mem_normalizedFactors {I P : Ideal (𝓞 K)}
    (hP : P ∈ normalizedFactors I) :
    ∃ p, ∃ _ : p ∈ (absNorm I).primeFactors, P ∈ primesOverFinset (span {(p : ℤ)}) (𝓞 K) := by
  have hI0 : I ≠ ⊥ := by
    rintro rfl
    rw [← Ideal.zero_eq_bot, normalizedFactors_zero] at hP
    exact Multiset.notMem_zero P hP
  have hn : absNorm I ≠ 0 := mt absNorm_eq_zero_iff.1 hI0
  obtain ⟨hPprime, hIP⟩ := (Ideal.mem_normalizedFactors_iff hI0).1 hP
  have hdvd : absNorm P ∣ absNorm I := absNorm_dvd_absNorm_of_le hIP
  have hP0 : absNorm P ≠ 0 := fun h ↦ hn (Nat.eq_zero_of_zero_dvd (h ▸ hdvd))
  have hmem := absNorm_mem P
  rw [← Nat.prod_factorization_pow_eq_self hP0, Nat.prod_factorization_eq_prod_primeFactors,
    Nat.cast_prod] at hmem
  obtain ⟨p, hp, hpP⟩ := hPprime.prod_mem_iff.1 hmem
  rw [Nat.cast_pow] at hpP
  have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  exact ⟨p, Nat.primeFactors_mono hdvd hn hp,
    NumberField.mem_primesOverFinset_span_natCast_iff.2 ⟨hPprime, hPprime.mem_of_pow_mem _ hpP⟩⟩

open IsDedekindDomain UniqueFactorizationMonoid in
/-- A prime `P` over a rational prime `p` occurs in an ideal `I` with multiplicity at most the
exponent of `p` in the norm of `I`: `P ^ c ∣ I` gives `p ^ (f c) ∣ absNorm I` for the inertia
degree `f ≥ 1`. For `I = ⊥` both sides are `0`. -/
theorem count_normalizedFactors_le_factorization {I P : Ideal (𝓞 K)} {p : ℕ} (hp : p.Prime)
    (hP : P ∈ primesOverFinset (span {(p : ℤ)}) (𝓞 K)) :
    (normalizedFactors I).count P ≤ (absNorm I).factorization p := by
  classical
  rcases eq_or_ne I ⊥ with rfl | hI0
  · rw [← Ideal.zero_eq_bot, normalizedFactors_zero, Multiset.count_zero]
    exact Nat.zero_le _
  have hn : absNorm I ≠ 0 := mt absNorm_eq_zero_iff.1 hI0
  have : Fact p.Prime := ⟨hp⟩
  have hp0 : span {(p : ℤ)} ≠ ⊥ := by simpa using hp.ne_zero
  obtain ⟨hPprime, hPover⟩ := (mem_primesOverFinset_iff hp0 _).1 hP
  set c := (normalizedFactors I).count P
  have hle : Multiset.replicate c P ≤ normalizedFactors I := Multiset.le_iff_count.2 fun Q ↦ by
    rw [Multiset.count_replicate]
    split_ifs with h
    · exact h ▸ le_rfl
    · exact Nat.zero_le _
  have hdvd : P ^ c ∣ I := by
    have h := Multiset.prod_dvd_prod_of_le hle
    rwa [Multiset.prod_replicate, prod_normalizedFactors_eq_self hI0] at h
  have hnorm : absNorm P ^ c ∣ absNorm I := by
    rw [← map_pow]
    exact map_dvd absNorm hdvd
  rw [← pow_inertiaDeg p P, ← pow_mul] at hnorm
  exact (Nat.le_mul_of_pos_left c (inertiaDeg_pos P ℤ)).trans
    ((hp.pow_dvd_iff_le_factorization hn).1 hnorm)

open IsDedekindDomain UniqueFactorizationMonoid Finset in
/-- The ideals of norm `n ≠ 0` number at most `τ(n) ^ [K : ℚ]`: an ideal is determined by the
multiplicities of the primes over the prime factors `p` of `n`, there are at most `[K : ℚ]` primes
over each `p`, and each multiplicity is at most the exponent of `p` in `n`. -/
private theorem ncard_setOf_absNorm_eq_le_card_divisors_pow {n : ℕ} (hn : n ≠ 0) :
    {I : Ideal (𝓞 K) | absNorm I = n}.ncard ≤ n.divisors.card ^ finrank ℚ K := by
  classical
  set T := n.primeFactors.pi fun p ↦
    (primesOverFinset (span {(p : ℤ)}) (𝓞 K)).pi fun _ ↦ range (n.factorization p + 1) with hT
  let φ : Ideal (𝓞 K) → (p : ℕ) → p ∈ n.primeFactors → (P : Ideal (𝓞 K)) →
      P ∈ primesOverFinset (span {(p : ℤ)}) (𝓞 K) → ℕ :=
    fun I _ _ P _ ↦ (normalizedFactors I).count P
  have hmaps : ∀ I ∈ {I : Ideal (𝓞 K) | absNorm I = n}, φ I ∈ (T : Set _) := by
    intro I hI
    rw [Set.mem_ofPred_eq] at hI
    refine mem_coe.2 <| mem_pi.2 fun p hp ↦ mem_pi.2 fun P hP ↦ mem_range.2 <|
      Nat.lt_succ_of_le ?_
    rw [← hI]
    exact count_normalizedFactors_le_factorization (Nat.prime_of_mem_primeFactors hp) hP
  have hinj : Set.InjOn φ {I | absNorm I = n} := by
    intro I hI J hJ hφ
    rw [Set.mem_ofPred_eq] at hI hJ
    have hI0 : I ≠ ⊥ := fun h ↦ hn (by rw [← hI, h, absNorm_bot])
    have hJ0 : J ≠ ⊥ := fun h ↦ hn (by rw [← hJ, h, absNorm_bot])
    rw [← prod_normalizedFactors_eq_self hI0, ← prod_normalizedFactors_eq_self hJ0]
    congr 1
    ext Q
    by_cases hQ : Q ∈ normalizedFactors I ∨ Q ∈ normalizedFactors J
    · obtain ⟨p, hp, hQp⟩ : ∃ p, ∃ _ : p ∈ n.primeFactors,
          Q ∈ primesOverFinset (span {(p : ℤ)}) (𝓞 K) := by
        rcases hQ with hQ | hQ
        · exact hI ▸ exists_mem_primesOverFinset_of_mem_normalizedFactors hQ
        · exact hJ ▸ exists_mem_primesOverFinset_of_mem_normalizedFactors hQ
      exact congrFun (congrFun (congrFun (congrFun hφ p) hp) Q) hQp
    · rw [not_or] at hQ
      rw [Multiset.count_eq_zero_of_notMem hQ.1, Multiset.count_eq_zero_of_notMem hQ.2]
  calc {I : Ideal (𝓞 K) | absNorm I = n}.ncard
      ≤ (T : Set _).ncard := Set.ncard_le_ncard_of_injOn φ hmaps hinj (finite_toSet T)
    _ = ∏ p ∈ n.primeFactors,
          (n.factorization p + 1) ^ #(primesOverFinset (span {(p : ℤ)}) (𝓞 K)) := by
        rw [Set.ncard_coe_finset, hT, card_pi]
        refine prod_congr rfl fun p _ ↦ ?_
        rw [card_pi, prod_const, card_range]
    _ ≤ ∏ p ∈ n.primeFactors, (n.factorization p + 1) ^ finrank ℚ K :=
        prod_le_prod fun p hp ↦ by
          have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
          exact Nat.pow_le_pow_right (Nat.succ_pos _)
            NumberField.card_primesOverFinset_le_finrank
    _ = n.divisors.card ^ finrank ℚ K := by rw [Nat.card_divisors hn, prod_pow]

/-- **The number of ideals of a given norm, by the divisor function.** In a number field `K` of
degree `d = [K : ℚ]`, for `n ≠ 0` the number `dedekindZetaCoeff K n` of integral ideals of `𝓞 K`
of absolute norm `n` is at most `τ(n) ^ d`, where `τ(n)` is the number of divisors of `n`. Unlike
`d ^ Ω n`, this is `O(n ^ ε)` for every `ε > 0`, uniformly in the fields of degree `d`. -/
theorem dedekindZetaCoeff_le_card_divisors_pow {n : ℕ} (hn : n ≠ 0) :
    dedekindZetaCoeff K n ≤ n.divisors.card ^ finrank ℚ K := by
  rw [← card_normFiber_eq_dedekindZetaCoeff K hn, ← Set.ncard_coe_finset]
  refine (Set.ncard_le_ncard_of_injOn Subtype.val (fun I hI ↦ ?_) Subtype.val_injective.injOn
    (Ring.HasFiniteQuotients.finite_absNorm_eq n)).trans
    (ncard_setOf_absNorm_eq_le_card_divisors_pow hn)
  simpa using hI

/-- **The number of nonzero ideals of a given norm, by the divisor function.** The norm fibre
`normFiber K n` has at most `τ(n) ^ [K : ℚ]` members. The fibre at `0` is empty. -/
theorem card_normFiber_le_card_divisors_pow (n : ℕ) :
    (normFiber K n).card ≤ n.divisors.card ^ finrank ℚ K := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [normFiber_zero]
  rw [card_normFiber_eq_dedekindZetaCoeff K hn]
  exact dedekindZetaCoeff_le_card_divisors_pow hn

universe u

/-- **A uniform bound for the number of ideals of a given norm.** For each degree `d` and each
`ε > 0` there is a constant `C > 0` such that in every number field `K` of degree `d` and for
every `n ≥ 1`, the number of integral ideals of `𝓞 K` of absolute norm `n` is at most `C n ^ ε`.
The constant does not depend on the field. -/
theorem exists_dedekindZetaCoeff_le_mul_rpow (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : Type u) [Field K] [NumberField K], finrank ℚ K = d →
      ∀ n : ℕ, n ≠ 0 → (dedekindZetaCoeff K n : ℝ) ≤ C * (n : ℝ) ^ ε := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨1, one_pos, fun K _ _ hK ↦ absurd hK finrank_pos.ne'⟩
  have hd' : (0 : ℝ) < d := Nat.cast_pos.2 hd
  obtain ⟨C, hC, h⟩ := exists_pos_card_divisors_le_rpow (div_pos hε hd')
  refine ⟨C ^ d, pow_pos hC d, fun K _ _ hK n hn ↦ ?_⟩
  calc (dedekindZetaCoeff K n : ℝ) ≤ (n.divisors.card : ℝ) ^ d := by
        exact_mod_cast hK ▸ dedekindZetaCoeff_le_card_divisors_pow hn
    _ ≤ (C * (n : ℝ) ^ (ε / d)) ^ d := pow_le_pow_left₀ (Nat.cast_nonneg _) (h n) d
    _ = C ^ d * (n : ℝ) ^ ε := by
        rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (ε / d)) d, ← Real.rpow_mul n.cast_nonneg,
          div_mul_cancel₀ ε hd'.ne']

/-- **A uniform bound for the number of ideals of bounded norm.** For each degree `d` and each
`ε > 0` there is a constant `C > 0` such that in every number field `K` of degree `d` and for
every real `X ≥ 0`, the number `∑_{1 ≤ n ≤ X} dedekindZetaCoeff K n` of nonzero integral ideals of
`𝓞 K` of absolute norm at most `X` is at most `C X ^ (1 + ε)`. -/
theorem exists_sum_Icc_dedekindZetaCoeff_le_mul_rpow (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : Type u) [Field K] [NumberField K], finrank ℚ K = d →
      ∀ X : ℝ, 0 ≤ X →
        ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (dedekindZetaCoeff K n : ℝ) ≤ C * X ^ (1 + ε) := by
  obtain ⟨C, hC, h⟩ := exists_dedekindZetaCoeff_le_mul_rpow.{u} d hε
  refine ⟨C, hC, fun K _ _ hK X hX ↦ ?_⟩
  rcases hX.eq_or_lt with rfl | hX0
  · simp [Real.zero_rpow (by linarith : 1 + ε ≠ 0)]
  calc ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (dedekindZetaCoeff K n : ℝ)
      ≤ ∑ _n ∈ Finset.Icc 1 ⌊X⌋₊, C * X ^ ε := Finset.sum_le_sum fun n hn ↦ by
        obtain ⟨hn1, hnX⟩ := Finset.mem_Icc.1 hn
        exact (h K hK n (Nat.pos_iff_ne_zero.1 hn1)).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow n.cast_nonneg ((Nat.cast_le.2 hnX).trans (Nat.floor_le hX0.le))
            hε.le) hC.le)
    _ = ⌊X⌋₊ * (C * X ^ ε) := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    _ ≤ X * (C * X ^ ε) := mul_le_mul_of_nonneg_right (Nat.floor_le hX0.le) (by positivity)
    _ = C * X ^ (1 + ε) := by
        rw [Real.rpow_add hX0, Real.rpow_one]
        ring

end TauCeti
