/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Zeta
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Trivial
public import TauCeti.NumberTheory.NumberField.ClassNumber.Minkowski
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.Card
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.RamificationInertia.Inertia
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Basic
import TauCeti.NumberTheory.ArithmeticFunction.DivisorBounds
import TauCeti.NumberTheory.ArithmeticFunction.Zeta
import TauCeti.NumberTheory.NumberField.Discriminant.RootDiscr
import TauCeti.NumberTheory.NumberField.PrimeIdeal
import TauCeti.RingTheory.DedekindDomain.Ideal.Basic
import TauCeti.RingTheory.Ideal.Norm.AbsNorm

/-!
# Bordellès' regulator-free class-number bounds and the Dedekind zeta divisor bound

In a number field `K` of degree `n = [K : ℚ]`, the number `a_K(m) = dedekindZetaCoeff K m` of
integral ideals of `𝓞 K` of absolute norm `m ≥ 1` is bounded by the `n`-fold divisor function
`τ_n(m) = (ζ ^ n) m` (`TauCeti.dedekindZetaCoeff_le_zeta_pow`), including at ramified primes.
Both arithmetic functions are multiplicative, and at a prime power `p ^ a` the unique prime-ideal
factorization of an ideal `I` of norm `p ^ a` satisfies
`∑_{P ∣ p} f(P) · v_P(I) = a`, where at most `n` primes `P` lie above `p` and every inertia degree
`f(P)` is positive; assigning `f(P) · v_P(I)` to an injection of the primes above `p` into `Fin n`
injects the norm fibre into the `(a + n - 1).choose (n - 1) = (ζ ^ n) (p ^ a)` weak compositions
of `a` into `n` parts.

Combining this coefficient bound with the class-group surjection from ideals of norm at most an
admissible bound `b` gives the class-number lemma in divisor-sum form
`h_K ≤ ∑_{1 ≤ m ≤ b} τ_n(m)` (`TauCeti.NumberField.classNumber_le_sum_Ioc_zeta_pow`,
Bordellès 2006, Lemma 1.1). Applying the Nicolas–Tenenbaum estimate
`ArithmeticFunction.sum_Ioc_zeta_pow_le_div_factorial_mul_log_add_pow` yields the bound
`h_K ≤ (b / (n - 1)!) (log b + n - 1) ^ (n - 1)` for every admissible `b`. Evaluating at the
admissible bound `b = √|d_K|` (`minkowskiClassBound_le_sqrt_abs_discr`) and using Minkowski's
discriminant inequality `2 (n - 1) / 3 ≤ log |d_K|` (strict for `n ≥ 2`) proves Bordellès'
general-parameter and regulator-free class-number bounds (`bordelles2002`, Theorem 5.3):

`h_K ≤ (2 ^ (n - 1) / (n - 1)!) √|d_K| (log |d_K|) ^ (n - 1)`.

## Main results

* `TauCeti.dedekindZetaCoeff_le_zeta_pow`, `TauCeti.card_absNormFiber_le_zeta_pow`:
  `dedekindZetaCoeff K m ≤ (ζ ^ [K : ℚ]) m` for `m ≠ 0`, and the norm-fibre form for all `m`.
* `TauCeti.card_idealsLE_le_sum_Ioc_zeta_pow`: `(idealsLE K x).card ≤ ∑_{1 ≤ m ≤ x} (ζ ^ n) m`.
* `TauCeti.NumberField.classNumber_le_card_idealsLE_of_forall_exists`,
  `TauCeti.NumberField.classNumber_le_sum_Ioc_zeta_pow`,
  `TauCeti.NumberField.classNumber_le_sum_Ioc_zeta_pow_of_minkowskiClassBound_le`:
  the class-number lemma for any admissible norm bound `b` and for `b ≥ minkowskiClassBound K`.
* `TauCeti.NumberField.classNumber_le_div_factorial_mul_log_add_pow`:
  `h_K ≤ (b / (n - 1)!) (log b + n - 1) ^ (n - 1)` for every admissible `b`.
* `TauCeti.NumberField.two_mul_finrank_sub_one_div_three_le_log_abs_discr`,
  `TauCeti.NumberField.two_mul_finrank_sub_one_div_three_lt_log_abs_discr`:
  Minkowski's logarithmic discriminant lower bound `2 (n - 1) / 3 ≤ log |d_K|` (strict for `n ≥ 2`).
* `TauCeti.NumberField.classNumber_le_bordelles_of_le`,
  `TauCeti.NumberField.classNumber_le_bordelles`: Bordellès' regulator-free class-number bounds.

## References

* O. Bordellès, *Explicit upper bounds for the average order of `d_n(m)` and application to class
  number*, J. Inequal. Pure Appl. Math. 3 (2002), Art. 38, Lemma 1.1 and Theorem 5.3.
* O. Bordellès, *An explicit Mertens' type inequality for arithmetic progressions*, J. Inequal.
  Pure Appl. Math. 7 (2006), Art. 56, Lemma 1.1.
-/

public section

open Finset Ideal IsDedekindDomain Module UniqueFactorizationMonoid
open scoped ArithmeticFunction.zeta NumberField nonZeroDivisors

namespace TauCeti

/-! ### Prime-power ideal counts via weak compositions -/

/-- If `I` is an ideal of `𝓞 K` of prime-power norm `p ^ a`, then every prime factor of `I` lies
over `p` and `∑_{P ∣ p} f(P) · v_P(I) = a`. -/
private lemma sum_inertiaDeg_mul_count_eq {K : Type*} [Field K] [NumberField K] {p a : ℕ}
    (hp : p.Prime) {I : Ideal (𝓞 K)} (hI : absNorm I = p ^ a) :
    (∀ Q ∈ normalizedFactors I, Q ∈ primesOverFinset (span {(p : ℤ)}) (𝓞 K)) ∧
      ∑ P ∈ primesOverFinset (span {(p : ℤ)}) (𝓞 K),
        P.inertiaDeg ℤ * (normalizedFactors I).count P = a := by
  have : Fact p.Prime := ⟨hp⟩
  have hI0 : I ≠ ⊥ := fun h ↦ pow_ne_zero a hp.ne_zero (hI.symm.trans (by simp [h]))
  have hp0 : span {(p : ℤ)} ≠ ⊥ := by simpa using hp.ne_zero
  have hmem : ∀ Q ∈ normalizedFactors I, Q ∈ primesOverFinset (span {(p : ℤ)}) (𝓞 K) := by
    intro Q hQ
    obtain ⟨q, hq, hQq⟩ := exists_mem_primesOverFinset_of_mem_normalizedFactors hQ
    rw [hI] at hq
    have hqp : q = p := by
      have hdvd : q ∣ p ^ a := Nat.dvd_of_mem_primeFactors hq
      exact (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hq) hp).mp
        ((Nat.prime_of_mem_primeFactors hq).dvd_of_dvd_pow hdvd)
    exact hqp ▸ hQq
  refine ⟨hmem, ?_⟩
  have hprod : (normalizedFactors I).prod = I :=
    associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors hI0)
  have hnorm_prod : absNorm I =
      ∏ P ∈ primesOverFinset (span {(p : ℤ)}) (𝓞 K),
        absNorm P ^ (normalizedFactors I).count P := by
    classical
    conv_lhs => rw [← hprod]
    rw [Finset.prod_multiset_count_of_subset (normalizedFactors I)
      (primesOverFinset (span {(p : ℤ)}) (𝓞 K))
      (fun Q hQ ↦ hmem Q (Multiset.mem_toFinset.mp hQ)), map_prod]
    refine prod_congr rfl fun P _ ↦ ?_
    rw [map_pow]
  have hpow : p ^ a = p ^ ∑ P ∈ primesOverFinset (span {(p : ℤ)}) (𝓞 K),
      P.inertiaDeg ℤ * (normalizedFactors I).count P := by
    rw [← hI, hnorm_prod, ← prod_pow_eq_pow_sum]
    refine prod_congr rfl fun P hP ↦ ?_
    obtain ⟨hPprime, hPover⟩ := (mem_primesOverFinset_iff hp0 _).mp hP
    have : P.IsMaximal := hPprime.isMaximal (ne_bot_of_liesOver_of_ne_bot hp0 P)
    rw [← pow_inertiaDeg p P, ← pow_mul]
  exact (Nat.pow_right_injective hp.two_le hpow).symm

/-- Padding a function on a finset `S` with zeros along `S.equivFin` to `Fin m` (`S.card ≤ m`)
preserves its sum. -/
private lemma sum_pad_equivFin {α : Type*} (S : Finset α) {m : ℕ}
    (hm : S.card ≤ m) (g : α → ℕ) :
    ∑ j : Fin m, (if hj : j.val < S.card then g (S.equivFin.symm ⟨j.val, hj⟩).val else 0) =
      ∑ P ∈ S, g P := by
  have hsplit :
      ∑ j : Fin m, (if hj : j.val < S.card then g (S.equivFin.symm ⟨j.val, hj⟩).val else 0) =
        ∑ j ∈ univ.filter (fun j : Fin m ↦ j.val < S.card),
          (if hj : j.val < S.card then g (S.equivFin.symm ⟨j.val, hj⟩).val else 0) := by
    rw [sum_filter]
    refine sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j.val < S.card <;> simp [hj]
  rw [hsplit]
  refine sum_bij (fun j hj ↦ (S.equivFin.symm ⟨j.val, (mem_filter.mp hj).2⟩).val) ?_ ?_ ?_ ?_
  · intro j hj
    exact (S.equivFin.symm ⟨j.val, (mem_filter.mp hj).2⟩).property
  · intro j₁ hj₁ j₂ hj₂ heq
    have h1 : (⟨j₁.val, (mem_filter.mp hj₁).2⟩ : Fin S.card) =
        ⟨j₂.val, (mem_filter.mp hj₂).2⟩ := S.equivFin.symm.injective (Subtype.ext heq)
    exact Fin.ext (congrArg (Fin.val : Fin S.card → ℕ) h1)
  · intro P hP
    let idx := S.equivFin ⟨P, hP⟩
    refine ⟨⟨idx.val, lt_of_lt_of_le idx.isLt hm⟩, mem_filter.mpr ⟨mem_univ _, idx.isLt⟩, ?_⟩
    simp [idx]
  · intro j hj
    simp [(mem_filter.mp hj).2]

/-- At a prime power `p ^ a`, the number of integral ideals of norm `p ^ a` is at most
`(a + n - 1).choose (n - 1)`, where `n = [K : ℚ]`. -/
private lemma dedekindZetaCoeff_prime_pow_le {K : Type*} [Field K] [NumberField K] {p : ℕ}
    (hp : p.Prime) (a : ℕ) :
    dedekindZetaCoeff K (p ^ a) ≤ (a + (finrank ℚ K - 1)).choose (finrank ℚ K - 1) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let S := primesOverFinset (span {(p : ℤ)}) (𝓞 K)
  let k := finrank ℚ K - 1
  have hk_eq : k + 1 = finrank ℚ K := Nat.sub_add_cancel Module.finrank_pos
  have hcard : S.card ≤ k + 1 := hk_eq.symm ▸ NumberField.card_primesOverFinset_le_finrank
  let U : Set (Fin (k + 1) → ℕ) := {f | ∑ i, f i = a}
  let φ : Ideal (𝓞 K) → Fin (k + 1) → ℕ := fun I j ↦
    if hj : j.val < S.card then
      let P := (S.equivFin.symm ⟨j.val, hj⟩).val
      P.inertiaDeg ℤ * (normalizedFactors I).count P
    else 0
  have hmaps : ∀ I ∈ {I : Ideal (𝓞 K) | absNorm I = p ^ a}, φ I ∈ U := fun I hI ↦
    (sum_pad_equivFin S hcard _).trans (sum_inertiaDeg_mul_count_eq hp hI).2
  have hinj : Set.InjOn φ {I : Ideal (𝓞 K) | absNorm I = p ^ a} := by
    intro I hI J hJ hφ
    have hI0 : I ≠ ⊥ := fun h ↦ pow_ne_zero a hp.ne_zero (hI.symm.trans (by simp [h]))
    have hJ0 : J ≠ ⊥ := fun h ↦ pow_ne_zero a hp.ne_zero (hJ.symm.trans (by simp [h]))
    refine eq_of_forall_count_normalizedFactors_eq hI0 hJ0 fun Q hQ ↦ ?_
    have hQS : Q ∈ S := hQ.elim (fun h ↦ (sum_inertiaDeg_mul_count_eq hp hI).1 Q h)
      (fun h ↦ (sum_inertiaDeg_mul_count_eq hp hJ).1 Q h)
    have hp0 : span {(p : ℤ)} ≠ ⊥ := by simpa using hp.ne_zero
    obtain ⟨hQprime, hQover⟩ := (mem_primesOverFinset_iff hp0 _).mp hQS
    have : Q.IsMaximal := hQprime.isMaximal (ne_bot_of_liesOver_of_ne_bot hp0 Q)
    let idx := S.equivFin ⟨Q, hQS⟩
    have hk_eq' := congrFun hφ ⟨idx.val, lt_of_lt_of_le idx.isLt hcard⟩
    simp only [φ, idx.isLt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply, idx] at hk_eq'
    exact Nat.eq_of_mul_eq_mul_left (inertiaDeg_pos Q ℤ) hk_eq'
  have hfin : U.Finite := Set.finite_coe_iff.mp <|
    Finite.of_equiv (Sym (Fin (k + 1)) a) (Sym.equivNatSumOfFintype (Fin (k + 1)) a)
  rw [dedekindZetaCoeff_eq_ncard]
  calc
    {I : Ideal (𝓞 K) | absNorm I = p ^ a}.ncard
        ≤ U.ncard := Set.ncard_le_ncard_of_injOn φ hmaps hinj hfin
    _ = Nat.card U := (Nat.card_coe_set_eq U).symm
    _ = Nat.card (Sym (Fin (k + 1)) a) :=
      Nat.card_congr (Sym.equivNatSumOfFintype (Fin (k + 1)) a).symm
    _ = (a + k).choose k := by
      rw [Nat.card_eq_fintype_card, Sym.card_sym_eq_choose, Fintype.card_fin,
        show k + 1 + a - 1 = a + k by omega]
      exact Nat.choose_symm_add

/-- **Sharp divisor bound for Dedekind zeta coefficients.** In a number field `K` of degree
`n = [K : ℚ]`, for every `m ≠ 0` the number `dedekindZetaCoeff K m` of integral ideals of `𝓞 K`
of absolute norm `m` is at most the `n`-fold divisor function `(ζ ^ n) m`. At `m = 0` this fails
because `dedekindZetaCoeff K 0 = 1` while `(ζ ^ n) 0 = 0`. -/
theorem dedekindZetaCoeff_le_zeta_pow {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (hm : m ≠ 0) :
    dedekindZetaCoeff K m ≤
      (ArithmeticFunction.zeta ^ finrank ℚ K : ArithmeticFunction ℕ) m := by
  have hmult_id : (normCoeff K (1 : IdealArithmeticFunction K)).IsMultiplicative :=
    IdealArithmeticFunction.isMultiplicative_one.normCoeff
  have hfac_nat : dedekindZetaCoeff K m =
      ∏ p ∈ m.primeFactors, dedekindZetaCoeff K (p ^ m.factorization p) := by
    apply Nat.cast_injective (R := ℂ)
    have h := hmult_id.multiplicative_factorization _ hm
    rw [normCoeff_one_apply, ite_eq_right hm, Finsupp.prod, Nat.support_factorization] at h
    rw [h, Nat.cast_prod]
    refine prod_congr rfl fun p hp ↦ ?_
    have hpow0 : p ^ m.factorization p ≠ 0 :=
      pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero
    rw [normCoeff_one_apply, ite_eq_right hpow0]
  have hmult_zeta :
      (ArithmeticFunction.zeta ^ finrank ℚ K : ArithmeticFunction ℕ).IsMultiplicative :=
    ArithmeticFunction.isMultiplicative_zeta.pow
  have hfac_zeta := hmult_zeta.multiplicative_factorization _ hm
  rw [Finsupp.prod, Nat.support_factorization] at hfac_zeta
  rw [hfac_nat, hfac_zeta]
  refine prod_le_prod fun p hp ↦ ?_
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hsucc : finrank ℚ K = (finrank ℚ K - 1) + 1 := (Nat.sub_add_cancel Module.finrank_pos).symm
  rw [hsucc, ArithmeticFunction.zeta_pow_succ_apply_prime_pow _ _ hprime]
  exact dedekindZetaCoeff_prime_pow_le hprime (m.factorization p)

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

namespace TauCeti.NumberField

/-! ### The class-number lemma for arbitrary admissible bounds -/

/-- Any real cutoff `b` such that every ideal class of `K` contains a nonzero integral ideal of
norm at most `b` satisfies `1 ≤ b`. -/
theorem one_le_of_forall_exists_ideal_absNorm_le (K : Type*) [Field K] [NumberField K] {b : ℝ}
    (hb : ∀ C : ClassGroup (𝓞 K),
      ∃ I : (Ideal (𝓞 K))⁰, ClassGroup.mk0 I = C ∧ (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ b) :
    1 ≤ b := by
  obtain ⟨I, -, hI⟩ := hb 1
  exact (Nat.one_le_cast.mpr (Ideal.absNorm_pos_of_nonZeroDivisors I)).trans hI

/-- **The class-number ideal-count lemma for an arbitrary admissible bound.** If every ideal class
of `K` contains a nonzero integral ideal of norm at most `b`, then `classNumber K` is at most the
number of nonzero integral ideals of norm at most `b`. -/
theorem classNumber_le_card_idealsLE_of_forall_exists (K : Type*) [Field K] [NumberField K]
    {b : ℝ}
    (hb : ∀ C : ClassGroup (𝓞 K),
      ∃ I : (Ideal (𝓞 K))⁰, ClassGroup.mk0 I = C ∧ (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ b) :
    _root_.NumberField.classNumber K ≤ (TauCeti.idealsLE K b).card := by
  classical
  have hM : Set.SurjOn ClassGroup.mk0 (TauCeti.idealsLE K b : Set (Ideal (𝓞 K))⁰)
      (Finset.univ : Finset (ClassGroup (𝓞 K))) := by
    intro C _
    obtain ⟨I, hI, hle⟩ := hb C
    exact ⟨I, (TauCeti.mem_normLE _).mpr hle, hI⟩
  have hcard := Finset.card_le_card_of_surjOn _ hM
  rwa [Finset.card_univ, ← _root_.NumberField.classNumber] at hcard

/-- **The class-number lemma in divisor-sum form** (Bordellès 2006, Lemma 1.1). For every real `b`
admissible for `K` (every ideal class contains a nonzero integral ideal of norm at most `b`),
`h_K ≤ ∑_{1 ≤ m ≤ b} (ζ ^ [K : ℚ]) m`. -/
theorem classNumber_le_sum_Ioc_zeta_pow (K : Type*) [Field K] [NumberField K] {b : ℝ}
    (hb : ∀ C : ClassGroup (𝓞 K),
      ∃ I : (Ideal (𝓞 K))⁰, ClassGroup.mk0 I = C ∧ (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ b) :
    _root_.NumberField.classNumber K ≤
      ∑ m ∈ Ioc 0 ⌊b⌋₊, (ArithmeticFunction.zeta ^ finrank ℚ K : ArithmeticFunction ℕ) m :=
  (classNumber_le_card_idealsLE_of_forall_exists K hb).trans
    (TauCeti.card_idealsLE_le_sum_Ioc_zeta_pow K b)

/-- **The class-number divisor-sum lemma above the Minkowski bound.** For every real
`b ≥ minkowskiClassBound K` (in particular `b = minkowskiClassBound K` or `b = √|d_K|`),
`h_K ≤ ∑_{1 ≤ m ≤ b} (ζ ^ [K : ℚ]) m`. -/
theorem classNumber_le_sum_Ioc_zeta_pow_of_minkowskiClassBound_le (K : Type*) [Field K]
    [NumberField K] {b : ℝ} (hb : minkowskiClassBound K ≤ b) :
    _root_.NumberField.classNumber K ≤
      ∑ m ∈ Ioc 0 ⌊b⌋₊, (ArithmeticFunction.zeta ^ finrank ℚ K : ArithmeticFunction ℕ) m :=
  (classNumber_le_card_idealsLE K hb).trans (TauCeti.card_idealsLE_le_sum_Ioc_zeta_pow K b)

/-- **Nicolas–Tenenbaum class-number bound.** For every real `b` admissible for `K`,
`h_K ≤ (b / (n - 1)!) (log b + n - 1) ^ (n - 1)`, where `n = [K : ℚ]`. -/
theorem classNumber_le_div_factorial_mul_log_add_pow (K : Type*) [Field K] [NumberField K]
    {b : ℝ}
    (hb : ∀ C : ClassGroup (𝓞 K),
      ∃ I : (Ideal (𝓞 K))⁰, ClassGroup.mk0 I = C ∧ (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ b) :
    (_root_.NumberField.classNumber K : ℝ) ≤
      b / ((finrank ℚ K - 1).factorial : ℝ) *
        (Real.log b + (finrank ℚ K - 1 : ℕ)) ^ (finrank ℚ K - 1) := by
  have hb1 : 1 ≤ b := one_le_of_forall_exists_ideal_absNorm_le K hb
  have hsucc : finrank ℚ K = (finrank ℚ K - 1) + 1 := (Nat.sub_add_cancel Module.finrank_pos).symm
  calc
    (_root_.NumberField.classNumber K : ℝ)
        ≤ ∑ m ∈ Ioc 0 ⌊b⌋₊,
            (((ArithmeticFunction.zeta ^ finrank ℚ K : ArithmeticFunction ℕ) m : ℕ) : ℝ) := by
      exact_mod_cast classNumber_le_sum_Ioc_zeta_pow K hb
    _ = ∑ m ∈ Ioc 0 ⌊b⌋₊,
          (((ArithmeticFunction.zeta ^ ((finrank ℚ K - 1) + 1) : ArithmeticFunction ℕ) m : ℕ) :
            ℝ) := by
      rw [← hsucc]
    _ ≤ b / ((finrank ℚ K - 1).factorial : ℝ) *
          (Real.log b + (finrank ℚ K - 1 : ℕ)) ^ (finrank ℚ K - 1) :=
      ArithmeticFunction.sum_Ioc_zeta_pow_le_div_factorial_mul_log_add_pow (finrank ℚ K - 1) hb1

/-! ### Minkowski's logarithmic discriminant bound and Bordellès' bounds -/

/-- `exp (2 / 3) < 2`, proved from `exp 1 < 2.7182818286` via
`(exp (2 / 3)) ^ 3 = (exp 1) ^ 2 < 8`. -/
private lemma exp_two_thirds_lt_two : Real.exp (2 / 3) < 2 := by
  have he : Real.exp 1 < 2.72 := Real.exp_one_lt_d9.trans (by norm_num)
  have hpow : Real.exp (2 / 3) ^ 3 < (2 : ℝ) ^ 3 := by
    rw [← Real.exp_natCast_mul]
    have h2 : Real.exp (((3 : ℕ) : ℝ) * (2 / 3 : ℝ)) = Real.exp 1 ^ 2 := by
      rw [← Real.exp_natCast_mul]
      norm_num
    rw [h2]
    nlinarith [Real.exp_pos 1]
  nlinarith [Real.exp_pos (2 / 3), sq_nonneg (Real.exp (2 / 3) - 2)]

/-- For every `n ≥ 2`, `exp (2 (n - 1) / 3) < minkowskiDiscrBound n`. -/
private lemma exp_two_mul_sub_one_div_three_lt_minkowskiDiscrBound :
    ∀ {n : ℕ}, 2 ≤ n → Real.exp (2 * ((n : ℝ) - 1) / 3) < minkowskiDiscrBound n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hval : minkowskiDiscrBound 2 = Real.pi ^ 2 / 4 := by
      rw [minkowskiDiscrBound_def]
      norm_num [Nat.factorial]
      ring
    rw [show (2 : ℝ) * (((2 : ℕ) : ℝ) - 1) / 3 = 2 / 3 by norm_num, hval]
    exact exp_two_thirds_lt_two.trans (by nlinarith)
  | succ k hk ih =>
    have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hbern : (2 : ℝ) ≤ (1 + (k : ℝ)⁻¹) ^ k := by
      have h := one_add_mul_le_pow (a := (k : ℝ)⁻¹) (by linarith [inv_nonneg.mpr hkpos.le]) k
      rw [mul_inv_cancel₀ hkpos.ne'] at h
      linarith
    have hstep : Real.exp (2 / 3) < Real.pi / 4 * (1 + (k : ℝ)⁻¹) ^ (2 * k) := by
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hsq : (4 : ℝ) ≤ (1 + (k : ℝ)⁻¹) ^ (2 * k) := by
        rw [mul_comm 2 k, pow_mul]
        nlinarith
      exact exp_two_thirds_lt_two.trans (by nlinarith)
    have hexp : Real.exp (2 * (((k + 1 : ℕ) : ℝ) - 1) / 3) =
        Real.exp (2 / 3) * Real.exp (2 * ((k : ℝ) - 1) / 3) := by
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    rw [hexp, minkowskiDiscrBound_succ]
    exact mul_lt_mul'' hstep ih (Real.exp_pos _).le (Real.exp_pos _).le

/-- **Minkowski's logarithmic discriminant lower bound (strict, `n ≥ 2`).** For every number field
`K` of degree `n = [K : ℚ] ≥ 2`, `2 (n - 1) / 3 < log |discr K|`. -/
theorem two_mul_finrank_sub_one_div_three_lt_log_abs_discr (K : Type*) [Field K] [NumberField K]
    (hn : 2 ≤ finrank ℚ K) :
    2 * ((finrank ℚ K : ℝ) - 1) / 3 < Real.log |(_root_.NumberField.discr K : ℝ)| := by
  have hlt : Real.exp (2 * ((finrank ℚ K : ℝ) - 1) / 3) < |(_root_.NumberField.discr K : ℝ)| := by
    simpa only [Int.cast_abs] using
      (exp_two_mul_sub_one_div_three_lt_minkowskiDiscrBound hn).trans_le
        (minkowskiDiscrBound_le_abs_discr K)
  have hpos : 0 < |(_root_.NumberField.discr K : ℝ)| := (Real.exp_pos _).trans hlt
  exact (Real.lt_log_iff_exp_lt hpos).mpr hlt

/-- **Minkowski's logarithmic discriminant lower bound.** For every number field `K` of degree
`n = [K : ℚ]`, `2 (n - 1) / 3 ≤ log |discr K|`. At `n = 1` both sides vanish (`0 ≤ 0`). -/
theorem two_mul_finrank_sub_one_div_three_le_log_abs_discr (K : Type*) [Field K]
    [NumberField K] :
    2 * ((finrank ℚ K : ℝ) - 1) / 3 ≤ Real.log |(_root_.NumberField.discr K : ℝ)| := by
  by_cases hn : 2 ≤ finrank ℚ K
  · exact (two_mul_finrank_sub_one_div_three_lt_log_abs_discr K hn).le
  · have h1 : finrank ℚ K = 1 := by
      have := Module.finrank_pos (R := ℚ) (M := K)
      omega
    have hdiscr : (1 : ℝ) ≤ |(_root_.NumberField.discr K : ℝ)| := by
      have hne : _root_.NumberField.discr K ≠ 0 := _root_.NumberField.discr_ne_zero K
      exact_mod_cast Int.one_le_abs hne
    rw [h1]
    simpa using Real.log_nonneg hdiscr

/-- **Bordellès' general regulator-free class-number bound** (Bordellès 2002, Theorem 5.3). For
every number field `K` of degree `n = [K : ℚ]` and every real `a` with
`2 (n - 1) / log |discr K| ≤ a`,
`h_K ≤ ((a + 1) / 2) ^ (n - 1) / (n - 1)! * √|discr K| * (log |discr K|) ^ (n - 1)`. -/
theorem classNumber_le_bordelles_of_le (K : Type*) [Field K] [NumberField K] {a : ℝ}
    (ha : 2 * ((finrank ℚ K : ℝ) - 1) / Real.log |(_root_.NumberField.discr K : ℝ)| ≤ a) :
    (_root_.NumberField.classNumber K : ℝ) ≤
      ((a + 1) / 2) ^ (finrank ℚ K - 1) / ((finrank ℚ K - 1).factorial : ℝ) *
        Real.sqrt |(_root_.NumberField.discr K : ℝ)| *
        Real.log |(_root_.NumberField.discr K : ℝ)| ^ (finrank ℚ K - 1) := by
  have hadm : ∀ C : ClassGroup (𝓞 K),
      ∃ I : (Ideal (𝓞 K))⁰, ClassGroup.mk0 I = C ∧
        (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ Real.sqrt |(_root_.NumberField.discr K : ℝ)| := by
    intro C
    obtain ⟨I, hI, hle⟩ := C.exists_ideal_of_absNorm_le_minkowskiClassBound
    exact ⟨I, hI, hle.trans (minkowskiClassBound_le_sqrt_abs_discr K)⟩
  have hnt := classNumber_le_div_factorial_mul_log_add_pow K hadm
  by_cases hn : 2 ≤ finrank ℚ K
  · have hlog_pos : 0 < Real.log |(_root_.NumberField.discr K : ℝ)| := by
      have h := two_mul_finrank_sub_one_div_three_lt_log_abs_discr K hn
      have hn2 : (2 : ℝ) ≤ finrank ℚ K := by exact_mod_cast hn
      linarith
    have hlog_sqrt :
        Real.log (Real.sqrt |(_root_.NumberField.discr K : ℝ)|) =
          Real.log |(_root_.NumberField.discr K : ℝ)| / 2 := Real.log_sqrt (abs_nonneg _)
    have hbase : Real.log (Real.sqrt |(_root_.NumberField.discr K : ℝ)|) +
        (finrank ℚ K - 1 : ℕ) ≤
        (a + 1) / 2 * Real.log |(_root_.NumberField.discr K : ℝ)| := by
      rw [hlog_sqrt, Nat.cast_sub (by omega : 1 ≤ finrank ℚ K), Nat.cast_one]
      have hmul := (div_le_iff₀ hlog_pos).mp ha
      linarith
    have hbase_nn : 0 ≤ Real.log (Real.sqrt |(_root_.NumberField.discr K : ℝ)|) +
        (finrank ℚ K - 1 : ℕ) := by
      rw [hlog_sqrt]
      positivity
    calc
      (_root_.NumberField.classNumber K : ℝ)
          ≤ Real.sqrt |(_root_.NumberField.discr K : ℝ)| / ((finrank ℚ K - 1).factorial : ℝ) *
              (Real.log (Real.sqrt |(_root_.NumberField.discr K : ℝ)|) +
                (finrank ℚ K - 1 : ℕ)) ^ (finrank ℚ K - 1) := hnt
      _ ≤ Real.sqrt |(_root_.NumberField.discr K : ℝ)| / ((finrank ℚ K - 1).factorial : ℝ) *
            ((a + 1) / 2 * Real.log |(_root_.NumberField.discr K : ℝ)|) ^ (finrank ℚ K - 1) := by
        gcongr
      _ = ((a + 1) / 2) ^ (finrank ℚ K - 1) / ((finrank ℚ K - 1).factorial : ℝ) *
            Real.sqrt |(_root_.NumberField.discr K : ℝ)| *
            Real.log |(_root_.NumberField.discr K : ℝ)| ^ (finrank ℚ K - 1) := by
        rw [mul_pow]
        ring
  · have h1 : finrank ℚ K = 1 := by
      have := Module.finrank_pos (R := ℚ) (M := K)
      omega
    simpa [h1] using hnt

/-- **Bordellès' regulator-free class-number bound** (Bordellès 2002, Theorem 5.3). For every
number field `K` of degree `n = [K : ℚ]` and discriminant `d_K`,
`h_K ≤ (2 ^ (n - 1) / (n - 1)!) √|d_K| (log |d_K|) ^ (n - 1)`. -/
theorem classNumber_le_bordelles (K : Type*) [Field K] [NumberField K] :
    (_root_.NumberField.classNumber K : ℝ) ≤
      2 ^ (finrank ℚ K - 1) / ((finrank ℚ K - 1).factorial : ℝ) *
        Real.sqrt |(_root_.NumberField.discr K : ℝ)| *
        Real.log |(_root_.NumberField.discr K : ℝ)| ^ (finrank ℚ K - 1) := by
  have ha : 2 * ((finrank ℚ K : ℝ) - 1) / Real.log |(_root_.NumberField.discr K : ℝ)| ≤ 3 := by
    by_cases hn : 2 ≤ finrank ℚ K
    · have hlog_pos : 0 < Real.log |(_root_.NumberField.discr K : ℝ)| := by
        have h := two_mul_finrank_sub_one_div_three_lt_log_abs_discr K hn
        have hn2 : (2 : ℝ) ≤ finrank ℚ K := by exact_mod_cast hn
        linarith
      rw [div_le_iff₀ hlog_pos]
      linarith [two_mul_finrank_sub_one_div_three_lt_log_abs_discr K hn]
    · have h1 : finrank ℚ K = 1 := by
        have := Module.finrank_pos (R := ℚ) (M := K)
        omega
      rw [h1]
      norm_num
  simpa only [show ((3 : ℝ) + 1) / 2 = 2 by norm_num] using
    classNumber_le_bordelles_of_le K ha

end TauCeti.NumberField
