/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.ArithmeticFunction.Zeta
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Trivial
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Data.Sym.Card
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.RamificationInertia.Inertia
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Basic
import TauCeti.NumberTheory.ArithmeticFunction.DivisorBounds
import TauCeti.NumberTheory.ArithmeticFunction.Zeta
import TauCeti.NumberTheory.NumberField.PrimeIdeal
import TauCeti.RingTheory.DedekindDomain.Ideal.Basic
import TauCeti.RingTheory.Ideal.Norm.AbsNorm

/-!
# The number of ideals of a given norm

In a number field `K` of degree `d = [K : ℚ]`, the number `dedekindZetaCoeff K n` of integral
ideals of `𝓞 K` of absolute norm `n` is at most `d ^ Ω n`, where `Ω n` counts the prime factors of
`n` with multiplicity; for `n ≠ 0` this is at most `n ^ log₂ d`. The same bound holds for the
finset `Ideal.absNormFiber (𝓞 K) n` of nonzero ideals of norm `n`, which for `n ≠ 0` has
`dedekindZetaCoeff K n` members (`TauCeti.card_absNormFiber_eq_dedekindZetaCoeff`).

The proof is an induction on `n`. For `n ≥ 2` let `p` be a prime factor of `n`. An ideal of norm
`n` has a prime factor `P` above `p` (Mathlib's `Ideal.exists_isMaximal_dvd_of_dvd_absNorm'`), so
it is `P * J` with `absNorm P * absNorm J = n`. There are at most `d` primes above `p`
(`TauCeti.NumberField.card_primesOverFinset_le_finrank`), and `absNorm P` is a power `p ^ f` with
`f ≥ 1`, so `Ω (absNorm J) ≤ Ω n - 1`; hence the count is at most `d · d ^ (Ω n - 1)`. The power
form follows from `ArithmeticFunction.pow_cardFactors_le_rpow_logb`, that is, from
`2 ^ Ω n ≤ n`.

For `d > 1` the bound `d ^ Ω n` is not `O(n ^ ε)` when `0 < ε < log₂ d`: at `n = 2 ^ k` it is
`n ^ log₂ d`. A finer count gives
`dedekindZetaCoeff K n ≤ (ζ ^ d) n ≤ τ(n) ^ d` for `n ≠ 0`, where `τ(n)` is the number of divisors
of `n` (Bordellès 2002, Lemma 1.1). Both `dedekindZetaCoeff K` and `ζ ^ d` are multiplicative. At
`p ^ a`, `I ↦ (P ↦ f(P) · v_P(I))` injects the norm fibre into the weak compositions of `a` indexed
by the at most `d` primes `P` over `p`, which number at most `(a + d - 1).choose (d - 1)`, that is,
`(ζ ^ d) (p ^ a)`. With the divisor bound `τ(n) = O(n ^ (ε / d))` this
is `O(n ^ ε)` with a constant depending only on `d` and `ε`, not on the field, and summing over
`n ≤ X` (`TauCeti.card_idealsLE_eq_sum_Icc_dedekindZetaCoeff`) bounds the number of ideals of norm
at most `X` by `O(X ^ (1 + ε))`.

## Main results

* `TauCeti.dedekindZetaCoeff_le_finrank_pow_cardFactors`: `dedekindZetaCoeff K n ≤ d ^ Ω n`
  for every `n : ℕ`.
* `TauCeti.card_absNormFiber_le_finrank_pow_cardFactors`:
  `(Ideal.absNormFiber (𝓞 K) n).card ≤ d ^ Ω n` for every `n : ℕ`.
* `TauCeti.dedekindZetaCoeff_le_rpow_logb_finrank`: for `n ≠ 0`,
  `dedekindZetaCoeff K n ≤ n ^ log₂ d`, with the real exponent `Real.logb 2 d`.

* `TauCeti.dedekindZetaCoeff_le_zeta_pow`, `TauCeti.card_absNormFiber_le_zeta_pow`,
  `TauCeti.card_idealsLE_le_sum_Ioc_zeta_pow`: the sharp bounds by `(ζ ^ d) m`, from
  `TauCeti.dedekindZetaCoeff_prime_pow_le_choose` and
  `TauCeti.dedekindZetaCoeff_eq_prod_primeFactors`.
* `TauCeti.dedekindZetaCoeff_le_card_divisors_pow`,
  `TauCeti.card_absNormFiber_le_card_divisors_pow`: `dedekindZetaCoeff K n ≤ τ(n) ^ d` for `n ≠ 0`,
  and the same for the norm fibre.
* `TauCeti.exists_dedekindZetaCoeff_le_mul_rpow`: for each `d` and `ε > 0` there is `C` with
  `dedekindZetaCoeff K n ≤ C n ^ ε` for every number field `K` of degree at most `d` and every
  `n ≥ 1`.
* `TauCeti.exists_card_idealsLE_le_mul_rpow`: with the same uniformity, the number of nonzero
  ideals of norm at most `X ≥ 0` is at most `C X ^ (1 + ε)`.

These bounds on a single norm fibre complement `NumberField.card_ideal_absNorm_le` (in
`TauCeti/NumberTheory/EffectiveBounds/IdealCount/Basic.lean`), which bounds the number of ideals
of norm at most `X`, and `TauCeti.card_absNormFiber_isBigO`, the non-explicit linear bound on a
fibre.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter I, Proposition 8.2: the fundamental identity
  `∑ eᵢ fᵢ = d`, which bounds the number of primes above a rational prime by `d`.
* O. Bordellès, *Explicit upper bounds for the average order of `d_n(m)` and application to class
  number*, J. Inequal. Pure Appl. Math. 3 (2002), Art. 38, Lemma 1.1: the bound
  `dedekindZetaCoeff K m ≤ τ_d(m)`.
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
both sides are `1`. For `n ≠ 0` the count is `(Ideal.absNormFiber (𝓞 K) n).card`
(`card_absNormFiber_eq_dedekindZetaCoeff`); that form is
`card_absNormFiber_le_finrank_pow_cardFactors`.
-/
theorem dedekindZetaCoeff_le_finrank_pow_cardFactors (n : ℕ) :
    dedekindZetaCoeff K n ≤ finrank ℚ K ^ Ω n := by
  rw [dedekindZetaCoeff_eq_ncard]
  exact ncard_setOf_absNorm_eq_le n

/-- **The number of nonzero ideals of a given norm.** In a number field `K` of degree
`d = [K : ℚ]`, the fibre `Ideal.absNormFiber (𝓞 K) n` of nonzero ideals of absolute norm `n` has
at most `d ^ Ω n` members. For `n ≠ 0` this is `dedekindZetaCoeff_le_finrank_pow_cardFactors`
through `card_absNormFiber_eq_dedekindZetaCoeff`; the fibre at `0` is empty. -/
theorem card_absNormFiber_le_finrank_pow_cardFactors (n : ℕ) :
    (Ideal.absNormFiber (𝓞 K) n).card ≤ finrank ℚ K ^ Ω n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Ideal.absNormFiber_zero]
  rw [card_absNormFiber_eq_dedekindZetaCoeff K hn]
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

open IsDedekindDomain UniqueFactorizationMonoid in
/-- **Binomial prime-power bound for Dedekind zeta coefficients.** In a number field `K` of degree
`d = [K : ℚ]`, for every rational prime `p` and every `a : ℕ`, the number
`dedekindZetaCoeff K (p ^ a)` of integral ideals of `𝓞 K` of absolute norm `p ^ a` is at most
`(a + (d - 1)).choose (d - 1)`. -/
theorem dedekindZetaCoeff_prime_pow_le_choose {p : ℕ} (hp : p.Prime) (a : ℕ) :
    dedekindZetaCoeff K (p ^ a) ≤ (a + (finrank ℚ K - 1)).choose (finrank ℚ K - 1) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let S := primesOverFinset (span {(p : ℤ)}) (𝓞 K)
  let U : Set (S → ℕ) := {f | ∑ P, f P = a}
  -- An ideal of norm `p ^ a` is recorded by its residue-degree-weighted multiplicities.
  let φ : Ideal (𝓞 K) → S → ℕ := fun I P ↦ P.val.inertiaDeg ℤ * (normalizedFactors I).count P.val
  have hmaps : ∀ I ∈ {I : Ideal (𝓞 K) | absNorm I = p ^ a}, φ I ∈ U := fun I hI ↦
    (Finset.sum_coe_sort S _).trans
      (Ideal.sum_primesOverFinset_inertiaDeg_mul_count_normalizedFactors_eq hp hI)
  have hinj : Set.InjOn φ {I : Ideal (𝓞 K) | absNorm I = p ^ a} := by
    intro I hI J hJ hφ
    rw [Set.mem_ofPred_eq] at hI hJ
    have hne {L : Ideal (𝓞 K)} (hL : absNorm L = p ^ a) : L ≠ ⊥ :=
      mt absNorm_eq_zero_iff.2 (hL.trans_ne (pow_ne_zero a hp.ne_zero))
    refine eq_of_forall_count_normalizedFactors_eq (hne hI) (hne hJ) fun Q hQ ↦ ?_
    have hQS : Q ∈ S := hQ.elim
      (Ideal.mem_primesOverFinset_of_mem_normalizedFactors_of_absNorm_dvd_pow hp hI.dvd)
      (Ideal.mem_primesOverFinset_of_mem_normalizedFactors_of_absNorm_dvd_pow hp hJ.dvd)
    have := Ideal.isMaximal_of_mem_primesOverFinset hQS
    exact Nat.eq_of_mul_eq_mul_left (inertiaDeg_pos Q ℤ) (congrFun hφ ⟨Q, hQS⟩)
  have hfin : U.Finite := Set.finite_coe_iff.mp <|
    Finite.of_equiv (Sym S a) (Sym.equivNatSumOfFintype S a)
  have hcard : S.card ≤ finrank ℚ K := NumberField.card_primesOverFinset_le_finrank
  rw [dedekindZetaCoeff_eq_ncard]
  calc
    {I : Ideal (𝓞 K) | absNorm I = p ^ a}.ncard
        ≤ U.ncard := Set.ncard_le_ncard_of_injOn φ hmaps hinj hfin
    _ = Nat.card U := (Nat.card_coe_set_eq U).symm
    _ = Nat.card (Sym S a) := Nat.card_congr (Sym.equivNatSumOfFintype S a).symm
    _ = (S.card + a - 1).choose a := by
      rw [Nat.card_eq_fintype_card, Sym.card_sym_eq_choose, Fintype.card_coe]
    _ ≤ (a + (finrank ℚ K - 1)).choose a := Nat.choose_le_choose a (by omega)
    _ = (a + (finrank ℚ K - 1)).choose (finrank ℚ K - 1) := Nat.choose_symm_add

/-- **Prime-power factorization of Dedekind zeta coefficients.** For every `m : ℕ` (including
`m = 0`, where both sides are `1`), `dedekindZetaCoeff K m` equals the product over the prime
factors `p` of `m` of `dedekindZetaCoeff K (p ^ m.factorization p)`. -/
theorem dedekindZetaCoeff_eq_prod_primeFactors (m : ℕ) :
    dedekindZetaCoeff K m =
      ∏ p ∈ m.primeFactors, dedekindZetaCoeff K (p ^ m.factorization p) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  apply Nat.cast_injective (R := ℂ)
  have h := (IdealArithmeticFunction.isMultiplicative_one (K := K)).normCoeff
    |>.multiplicative_factorization _ hm
  rw [normCoeff_one_apply, ite_eq_right hm, Nat.prod_factorization_eq_prod_primeFactors] at h
  rw [h, Nat.cast_prod]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  rw [normCoeff_one_apply, ite_eq_right (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)]

/-- **Sharp divisor bound for Dedekind zeta coefficients.** In a number field `K` of degree
`d = [K : ℚ]`, for every `m ≠ 0` the number `dedekindZetaCoeff K m` of integral ideals of `𝓞 K`
of absolute norm `m` is at most the `d`-fold divisor function `(ζ ^ d) m`. At `m = 0` this fails
because `dedekindZetaCoeff K 0 = 1` while `(ζ ^ d) 0 = 0`. -/
theorem dedekindZetaCoeff_le_zeta_pow {m : ℕ} (hm : m ≠ 0) :
    dedekindZetaCoeff K m ≤ (zeta ^ finrank ℚ K : ArithmeticFunction ℕ) m := by
  have hmult : (zeta ^ finrank ℚ K : ArithmeticFunction ℕ).IsMultiplicative :=
    isMultiplicative_zeta.pow
  rw [dedekindZetaCoeff_eq_prod_primeFactors, hmult.multiplicative_factorization _ hm,
    Nat.prod_factorization_eq_prod_primeFactors]
  refine Finset.prod_le_prod fun p hp ↦ ?_
  have hprime := Nat.prime_of_mem_primeFactors hp
  rw [← Nat.sub_add_cancel (Module.finrank_pos (R := ℚ) (M := K)),
    zeta_pow_succ_apply_prime_pow _ _ hprime]
  exact dedekindZetaCoeff_prime_pow_le_choose hprime (m.factorization p)

/-- **Sharp divisor bound for the ideal norm fibre.** In a number field `K` of degree
`d = [K : ℚ]`, the finset `Ideal.absNormFiber (𝓞 K) m` of nonzero ideals of norm `m` has at most
`(ζ ^ d) m` members for every `m : ℕ`, including `m = 0` where both sides are `0`. -/
theorem card_absNormFiber_le_zeta_pow (m : ℕ) :
    (Ideal.absNormFiber (𝓞 K) m).card ≤ (zeta ^ finrank ℚ K : ArithmeticFunction ℕ) m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [Ideal.absNormFiber_zero]
  rw [card_absNormFiber_eq_dedekindZetaCoeff K hm]
  exact dedekindZetaCoeff_le_zeta_pow hm

variable (K) in
/-- **Divisor-sum bound for the ideal count.** In a number field `K` of degree `d = [K : ℚ]`, the
number of nonzero integral ideals of norm at most `x` is at most `∑_{1 ≤ m ≤ x} (ζ ^ d) m`. -/
theorem card_idealsLE_le_sum_Ioc_zeta_pow (x : ℝ) :
    (idealsLE K x).card ≤
      ∑ m ∈ Finset.Ioc 0 ⌊x⌋₊, (zeta ^ finrank ℚ K : ArithmeticFunction ℕ) m := by
  rw [card_idealsLE_eq_sum_Icc_dedekindZetaCoeff, ← Finset.Icc_add_one_left_eq_Ioc, zero_add]
  exact Finset.sum_le_sum fun m hm ↦
    dedekindZetaCoeff_le_zeta_pow (Nat.one_le_iff_ne_zero.mp (Finset.mem_Icc.mp hm).1)

/-- **The number of ideals of a given norm, by the divisor function.** In a number field `K` of
degree `d = [K : ℚ]`, for `n ≠ 0` the number `dedekindZetaCoeff K n` of integral ideals of `𝓞 K`
of absolute norm `n` is at most `τ(n) ^ d`, where `τ(n)` is the number of divisors of `n`. This is
`O(n ^ ε)` for every `ε > 0`, uniformly in the fields of degree `d`; for `d > 1` the bound
`d ^ Ω n` is not `O(n ^ ε)` when `ε < log₂ d`. -/
theorem dedekindZetaCoeff_le_card_divisors_pow {n : ℕ} (hn : n ≠ 0) :
    dedekindZetaCoeff K n ≤ n.divisors.card ^ finrank ℚ K :=
  (dedekindZetaCoeff_le_zeta_pow hn).trans (zeta_pow_apply_le_card_divisors_pow _ n)

/-- **The number of nonzero ideals of a given norm, by the divisor function.** The norm fibre
`Ideal.absNormFiber (𝓞 K) n` has at most `τ(n) ^ [K : ℚ]` members. The fibre at `0` is empty. -/
theorem card_absNormFiber_le_card_divisors_pow (n : ℕ) :
    (Ideal.absNormFiber (𝓞 K) n).card ≤ n.divisors.card ^ finrank ℚ K :=
  (card_absNormFiber_le_zeta_pow n).trans (zeta_pow_apply_le_card_divisors_pow _ n)

universe u

/-- **A uniform bound for the number of ideals of a given norm.** For each `d` and each `ε > 0`
there is a constant `C > 0` such that in every number field `K` of degree at most `d` and for
every `n ≥ 1`, the number of integral ideals of `𝓞 K` of absolute norm `n` is at most `C n ^ ε`.
The constant does not depend on the field. -/
theorem exists_dedekindZetaCoeff_le_mul_rpow (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : Type u) [Field K] [NumberField K], finrank ℚ K ≤ d →
      ∀ n : ℕ, n ≠ 0 → (dedekindZetaCoeff K n : ℝ) ≤ C * (n : ℝ) ^ ε := by
  obtain ⟨C, hC, h⟩ := exists_pos_card_divisors_pow_le_rpow d hε
  refine ⟨C, hC, fun K _ _ hK n hn ↦ ?_⟩
  have hτ : 1 ≤ n.divisors.card := Finset.card_pos.2 (Nat.nonempty_divisors.2 hn)
  calc (dedekindZetaCoeff K n : ℝ) ≤ (n.divisors.card : ℝ) ^ d := by
        exact_mod_cast (dedekindZetaCoeff_le_card_divisors_pow hn).trans
          (Nat.pow_le_pow_right hτ hK)
    _ ≤ C * (n : ℝ) ^ ε := h n hn

/-- **A uniform bound for the number of ideals of bounded norm.** For each `d` and each `ε > 0`
there is a constant `C > 0` such that in every number field `K` of degree at most `d` and for
every real `X ≥ 0`, the number `(idealsLE K X).card` of nonzero integral ideals of `𝓞 K` of
absolute norm at most `X` is at most `C X ^ (1 + ε)`. -/
theorem exists_card_idealsLE_le_mul_rpow (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : Type u) [Field K] [NumberField K], finrank ℚ K ≤ d →
      ∀ X : ℝ, 0 ≤ X → ((idealsLE K X).card : ℝ) ≤ C * X ^ (1 + ε) := by
  obtain ⟨C, hC, h⟩ := exists_dedekindZetaCoeff_le_mul_rpow.{u} d hε
  refine ⟨C, hC, fun K _ _ hK X hX ↦ ?_⟩
  rw [card_idealsLE_eq_sum_Icc_dedekindZetaCoeff, Nat.cast_sum]
  rcases hX.eq_or_lt with rfl | hX0
  · simp [Real.zero_rpow (by linarith : 1 + ε ≠ 0)]
  calc ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (dedekindZetaCoeff K n : ℝ)
      ≤ ∑ _n ∈ Finset.Icc 1 ⌊X⌋₊, C * X ^ ε := Finset.sum_le_sum fun n hn ↦ by
        obtain ⟨hn1, hnX⟩ := Finset.mem_Icc.1 hn
        exact (h K hK n (Nat.pos_iff_ne_zero.1 hn1)).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow n.cast_nonneg ((Nat.cast_le.2 hnX).trans (Nat.floor_le hX0.le))
            hε.le) hC.le)
    _ = ⌊X⌋₊ * (C * X ^ ε) := by simp [Finset.sum_const, Nat.card_Icc]
    _ ≤ X * (C * X ^ ε) := mul_le_mul_of_nonneg_right (Nat.floor_le hX0.le) (by positivity)
    _ = C * X ^ (1 + ε) := by
        rw [Real.rpow_add hX0, Real.rpow_one]
        ring

end TauCeti
