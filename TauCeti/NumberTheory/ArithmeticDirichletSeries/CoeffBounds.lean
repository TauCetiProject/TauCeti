/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ArithmeticFunction.Zeta
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Trivial
import Mathlib.Data.Sym.Card
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Basic
import TauCeti.NumberTheory.ArithmeticFunction.Zeta
import TauCeti.NumberTheory.NumberField.PrimeIdeal
import TauCeti.RingTheory.DedekindDomain.Ideal.Basic

/-!
# Sharp divisor bounds for Dedekind zeta coefficients

In a number field `K` of degree `n = [K : ℚ]`, the number `a_K(m) = dedekindZetaCoeff K m` of
integral ideals of `𝓞 K` of absolute norm `m ≥ 1` is bounded by the `n`-fold divisor function
`τ_n(m) = (ζ ^ n) m` (`TauCeti.dedekindZetaCoeff_le_zeta_pow`), including at ramified primes.
Both arithmetic functions are multiplicative, and at a prime power `p ^ a` the unique prime-ideal
factorization of an ideal `I` of norm `p ^ a` satisfies `∑_{P ∣ p} f(P) · v_P(I) = a`, where the
set `S` of primes above `p` has cardinality at most `n` and every inertia degree `f(P)` is
positive. Mapping `I` to `P ↦ f(P) · v_P(I)` injects the norm fibre into the
`(S.card + a - 1).choose a ≤ (a + n - 1).choose (n - 1) = (ζ ^ n) (p ^ a)` weak compositions of
`a` indexed by `S`.

Summing the coefficient bound over `1 ≤ m ≤ x` bounds the number of nonzero integral ideals of
absolute norm at most `x` by the partial sum `∑_{1 ≤ m ≤ x} τ_n(m)`
(`TauCeti.card_idealsLE_le_sum_Ioc_zeta_pow`).

## Main results

* `TauCeti.dedekindZetaCoeff_prime_pow_le_choose`:
  `dedekindZetaCoeff K (p ^ a) ≤ (a + ([K : ℚ] - 1)).choose ([K : ℚ] - 1)` for `p` prime.
* `TauCeti.dedekindZetaCoeff_eq_prod_primeFactors`:
  `dedekindZetaCoeff K m = ∏ p ∈ m.primeFactors, dedekindZetaCoeff K (p ^ m.factorization p)`.
* `TauCeti.dedekindZetaCoeff_le_zeta_pow`: `dedekindZetaCoeff K m ≤ (ζ ^ [K : ℚ]) m` for `m ≠ 0`.
* `TauCeti.card_absNormFiber_le_zeta_pow`: `(Ideal.absNormFiber (𝓞 K) m).card ≤ (ζ ^ [K : ℚ]) m`
  for every `m : ℕ`.
* `TauCeti.card_idealsLE_le_sum_Ioc_zeta_pow`:
  `(idealsLE K x).card ≤ ∑ m ∈ Ioc 0 ⌊x⌋₊, (ζ ^ [K : ℚ]) m`.

## References

* O. Bordellès, *Explicit upper bounds for the average order of `d_n(m)` and application to class
  number*, J. Inequal. Pure Appl. Math. 3 (2002), Art. 38, Lemma 1.1.
* O. Bordellès, *An explicit Mertens' type inequality for arithmetic progressions*, J. Inequal.
  Pure Appl. Math. 7 (2006), Art. 56, Lemma 1.1.
-/

public section

open Finset Ideal IsDedekindDomain Module UniqueFactorizationMonoid
open scoped ArithmeticFunction.zeta NumberField

namespace TauCeti

/-! ### Prime-power ideal counts via weak compositions -/

/-- **Binomial prime-power bound for Dedekind zeta coefficients.** In a number field `K` of degree
`n = [K : ℚ]`, for every rational prime `p` and every `a : ℕ`, the number
`dedekindZetaCoeff K (p ^ a)` of integral ideals of `𝓞 K` of absolute norm `p ^ a` is at most
`(a + (n - 1)).choose (n - 1)`. -/
theorem dedekindZetaCoeff_prime_pow_le_choose {K : Type*} [Field K] [NumberField K] {p : ℕ}
    (hp : p.Prime) (a : ℕ) :
    dedekindZetaCoeff K (p ^ a) ≤ (a + (finrank ℚ K - 1)).choose (finrank ℚ K - 1) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let S := primesOverFinset (span {(p : ℤ)}) (𝓞 K)
  let U : Set (S → ℕ) := {f | ∑ P, f P = a}
  let φ : Ideal (𝓞 K) → S → ℕ := fun I P ↦ P.val.inertiaDeg ℤ * (normalizedFactors I).count P.val
  have hmaps : ∀ I ∈ {I : Ideal (𝓞 K) | absNorm I = p ^ a}, φ I ∈ U := fun I hI ↦
    (Finset.sum_coe_sort S _).trans
      (NumberField.sum_primesOverFinset_inertiaDeg_mul_count_normalizedFactors_eq hp hI)
  have hinj : Set.InjOn φ {I : Ideal (𝓞 K) | absNorm I = p ^ a} := by
    intro I hI J hJ hφ
    have hI0 : I ≠ ⊥ := fun h ↦ pow_ne_zero a hp.ne_zero (hI.symm.trans (by simp [h]))
    have hJ0 : J ≠ ⊥ := fun h ↦ pow_ne_zero a hp.ne_zero (hJ.symm.trans (by simp [h]))
    refine eq_of_forall_count_normalizedFactors_eq hI0 hJ0 fun Q hQ ↦ ?_
    have hQS : Q ∈ S := hQ.elim
      (NumberField.mem_primesOverFinset_of_mem_normalizedFactors_of_absNorm_dvd_pow hp
        (Set.mem_ofPred.mp hI).dvd)
      (NumberField.mem_primesOverFinset_of_mem_normalizedFactors_of_absNorm_dvd_pow hp
        (Set.mem_ofPred.mp hJ).dvd)
    have hp0 : span {(p : ℤ)} ≠ ⊥ := by simpa using hp.ne_zero
    obtain ⟨hQprime, hQover⟩ := (mem_primesOverFinset_iff hp0 _).mp hQS
    have : Q.IsMaximal := hQprime.isMaximal (ne_bot_of_liesOver_of_ne_bot hp0 Q)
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
    _ ≤ (a + (finrank ℚ K - 1)).choose a := by
      have hle : S.card + a - 1 ≤ a + (finrank ℚ K - 1) := by
        have := Module.finrank_pos (R := ℚ) (M := K)
        omega
      exact Nat.choose_le_choose a hle
    _ = (a + (finrank ℚ K - 1)).choose (finrank ℚ K - 1) := Nat.choose_symm_add

/-- **Prime-power factorization of Dedekind zeta coefficients.** For every `m : ℕ` (including
`m = 0`, where both sides are `1`), `dedekindZetaCoeff K m` equals the product over the prime
factors `p` of `m` of `dedekindZetaCoeff K (p ^ m.factorization p)`. -/
theorem dedekindZetaCoeff_eq_prod_primeFactors {K : Type*} [Field K] [NumberField K] (m : ℕ) :
    dedekindZetaCoeff K m =
      ∏ p ∈ m.primeFactors, dedekindZetaCoeff K (p ^ m.factorization p) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  apply Nat.cast_injective (R := ℂ)
  have hmult_id : (normCoeff K (1 : IdealArithmeticFunction K)).IsMultiplicative :=
    IdealArithmeticFunction.isMultiplicative_one.normCoeff
  have h := hmult_id.multiplicative_factorization _ hm
  rw [normCoeff_one_apply, ite_eq_right hm, Finsupp.prod, Nat.support_factorization] at h
  rw [h, Nat.cast_prod]
  refine prod_congr rfl fun p hp ↦ ?_
  have hpow0 : p ^ m.factorization p ≠ 0 :=
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero
  rw [normCoeff_one_apply, ite_eq_right hpow0]

/-- **Sharp divisor bound for Dedekind zeta coefficients.** In a number field `K` of degree
`n = [K : ℚ]`, for every `m ≠ 0` the number `dedekindZetaCoeff K m` of integral ideals of `𝓞 K`
of absolute norm `m` is at most the `n`-fold divisor function `(ζ ^ n) m`. At `m = 0` this fails
because `dedekindZetaCoeff K 0 = 1` while `(ζ ^ n) 0 = 0`. -/
theorem dedekindZetaCoeff_le_zeta_pow {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (hm : m ≠ 0) :
    dedekindZetaCoeff K m ≤
      (ArithmeticFunction.zeta ^ finrank ℚ K : ArithmeticFunction ℕ) m := by
  have hmult_zeta :
      (ArithmeticFunction.zeta ^ finrank ℚ K : ArithmeticFunction ℕ).IsMultiplicative :=
    ArithmeticFunction.isMultiplicative_zeta.pow
  have hfac_zeta := hmult_zeta.multiplicative_factorization _ hm
  rw [Finsupp.prod, Nat.support_factorization] at hfac_zeta
  rw [dedekindZetaCoeff_eq_prod_primeFactors, hfac_zeta]
  refine prod_le_prod fun p hp ↦ ?_
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hsucc : finrank ℚ K = (finrank ℚ K - 1) + 1 := (Nat.sub_add_cancel Module.finrank_pos).symm
  rw [hsucc, ArithmeticFunction.zeta_pow_succ_apply_prime_pow _ _ hprime]
  exact dedekindZetaCoeff_prime_pow_le_choose hprime (m.factorization p)

/-- **Sharp divisor bound for the ideal norm fibre.** In a number field `K` of degree
`n = [K : ℚ]`, the finset `Ideal.absNormFiber (𝓞 K) m` of nonzero ideals of norm `m` has at most
`(ζ ^ n) m` members for every `m : ℕ`, including `m = 0` where both sides are `0`. -/
theorem card_absNormFiber_le_zeta_pow {K : Type*} [Field K] [NumberField K] (m : ℕ) :
    (Ideal.absNormFiber (𝓞 K) m).card ≤
      (ArithmeticFunction.zeta ^ finrank ℚ K : ArithmeticFunction ℕ) m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [Ideal.absNormFiber_zero]
  rw [card_absNormFiber_eq_dedekindZetaCoeff K hm]
  exact dedekindZetaCoeff_le_zeta_pow hm

/-- **Divisor-sum bound for the ideal count.** In a number field `K` of degree `n = [K : ℚ]`, the
number of nonzero integral ideals of norm at most `x` is at most `∑_{1 ≤ m ≤ x} (ζ ^ n) m`. -/
theorem card_idealsLE_le_sum_Ioc_zeta_pow (K : Type*) [Field K] [NumberField K] (x : ℝ) :
    (idealsLE K x).card ≤
      ∑ m ∈ Ioc 0 ⌊x⌋₊, (ArithmeticFunction.zeta ^ finrank ℚ K : ArithmeticFunction ℕ) m := by
  rw [card_idealsLE_eq_sum_Icc_dedekindZetaCoeff, ← Icc_add_one_left_eq_Ioc, zero_add]
  exact sum_le_sum fun m hm ↦ dedekindZetaCoeff_le_zeta_pow (Nat.one_le_iff_ne_zero.mp
    (mem_Icc.mp hm).1)

end TauCeti
