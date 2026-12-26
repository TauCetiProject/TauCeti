/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.NumberTheory.Harmonic.Defs
public import TauCeti.NumberTheory.Bernoulli.HigherOrder
import Mathlib.Algebra.Group.ForwardDiff
import TauCeti.Combinatorics.Enumerative.ExponentialFormula.SetPartitions
import TauCeti.Combinatorics.Enumerative.Stirling.Basic
import TauCeti.Combinatorics.Enumerative.Stirling.SpecialValues
import TauCeti.RingTheory.PowerSeries.CharacteristicSeries

/-!
# Nörlund polynomials

The Bernoulli polynomials of order `a` at `0`, `B_n^{(a)}(0) = n! [tⁿ] (t/(eᵗ - 1))^a`, are a
polynomial in the order `a`: the **Nörlund polynomial** `B_n^{(x)} ∈ ℚ[X]`, defined as `n!` times
the coefficient of `tⁿ` in the power of order `X` of `t/(eᵗ - 1)` over `ℚ[X]`. It has degree `n` and
leading coefficient `(-1/2)ⁿ`. At the special orders `-k`, `n` and `n + 1` it gives the Stirling
numbers of both kinds and the harmonic numbers, and since its `(n + 1)`-st forward difference
vanishes, the Bernoulli number `Bₙ = B_n^{(1)}(0)` is a combination of Stirling numbers of the
second kind.

## Main definitions

* `TauCeti.norlundPolynomial n`: the Nörlund polynomial `B_n^{(x)}`.

## Main results

* `TauCeti.aeval_norlundPolynomial`: `B_n^{(x)}` at `x = a` is `B_n^{(a)}(0)`, for `a` in any
  commutative `ℚ`-algebra with a binomial ring structure.
* `TauCeti.natDegree_norlundPolynomial`: `B_n^{(x)}` has degree `n` and leading coefficient
  `(-1/2)ⁿ`.
* `TauCeti.choose_mul_higherOrderBernoulli_neg_natCast`: `(n + k choose k) B_n^{(-k)}(0) =
  S(n + k, k)`.
* `TauCeti.neg_one_pow_mul_stirlingFirst_eq_higherOrderBernoulli`: `(-1)^(n - m) [n, m] =
  (n - 1 choose m - 1) B_{n-m}^{(n)}(0)` for `n, m ≥ 1`.
* `TauCeti.harmonic_eq_higherOrderBernoulli`: `Hₙ = (-1)^(n-1)/(n-1)! · B_{n-1}^{(n+1)}(0)` for
  `n ≥ 1`.
* `TauCeti.bernoulli_eq_sum_stirlingSecond_div_choose`:
  `Bₙ = ∑_{k ≤ n} (-1)ᵏ (n + 1 choose k + 1) S(n + k, k) / (n + k choose k)`.

## References

* S. Roman, *The Umbral Calculus*, Academic Press, 1984, §4.2.2, pp. 99–100.
* [DLMF] K. Dilcher, Bernoulli and Euler Polynomials, Chapter 24 of F. W. J. Olver,
  D. W. Lozier, R. F. Boisvert and C. W. Clark (eds.), *NIST Handbook of Mathematical
  Functions*, Cambridge University Press, 2010, 24.15.7 and 24.16.9, p. 596.
-/

public section

open Finset
open PowerSeries hiding C
open scoped Nat

namespace TauCeti

/-- The **Nörlund polynomial** `B_n^{(x)} = n! [tⁿ] (t/(eᵗ - 1))^x`, the numbers `B_n^{(a)}(0)` as a
polynomial in the order. -/
noncomputable def norlundPolynomial (n : ℕ) : Polynomial ℚ :=
  (n ! : Polynomial ℚ) * coeff n ((bernoulliPowerSeries (Polynomial ℚ)).binomialPow
    (Polynomial.X : Polynomial ℚ))

/-- The defining formula of the Nörlund polynomial. -/
theorem norlundPolynomial_def (n : ℕ) :
    norlundPolynomial n = (n ! : Polynomial ℚ) *
      coeff n ((bernoulliPowerSeries (Polynomial ℚ)).binomialPow (Polynomial.X : Polynomial ℚ)) :=
  (rfl)

/-- **Specialization of the Nörlund polynomial**: `B_n^{(x)}` at `x = a` is `B_n^{(a)}(0)`. -/
theorem aeval_norlundPolynomial {K : Type*} [CommRing K] [Algebra ℚ K] [BinomialRing K] (a : K)
    (n : ℕ) : Polynomial.aeval a (norlundPolynomial n) = (higherOrderBernoulli K a n).eval 0 := by
  have h := map_binomialPow (constantCoeff_bernoulliPowerSeries (Polynomial ℚ))
    (Polynomial.aeval a : Polynomial ℚ →ₐ[ℚ] K).toRingHom Polynomial.X
  rw [map_bernoulliPowerSeries] at h
  have hc := congrArg (coeff n) h
  rw [coeff_map] at hc
  rw [higherOrderBernoulli_eval_zero, norlundPolynomial_def, map_mul, map_natCast]
  congr 1
  simpa using hc

/-- The coefficients `[tⁿ] (t/(eᵗ - 1) - 1)ᵏ` that expand the Nörlund polynomial in the binomial
polynomials vanish for `n < k`. -/
private theorem coeff_bernoulliPowerSeries_sub_one_pow_eq_zero {n k : ℕ} (h : n < k) :
    coeff n ((bernoulliPowerSeries ℚ - 1) ^ k) = 0 := by
  have hX : X ∣ bernoulliPowerSeries ℚ - 1 := X_dvd_iff.mpr (by simp)
  exact X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd hX k) n h

/-- The top coefficient `[tⁿ] (t/(eᵗ - 1) - 1)ⁿ` is `(-1/2)ⁿ`. -/
private theorem coeff_bernoulliPowerSeries_sub_one_pow_self (n : ℕ) :
    coeff n ((bernoulliPowerSeries ℚ - 1) ^ n) = (-1 / 2) ^ n := by
  obtain ⟨G, hG⟩ : X ∣ bernoulliPowerSeries ℚ - 1 := X_dvd_iff.mpr (by simp)
  have h1 : constantCoeff G = -1 / 2 := by
    have := congrArg (coeff 1) hG
    rw [map_sub, coeff_bernoulliPowerSeries, coeff_one, ite_eq_right one_ne_zero,
      coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply] at this
    rw [← this]
    norm_num [bernoulli_one]
  rw [hG, mul_pow, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
    coeff_zero_eq_constantCoeff_apply, map_pow, h1]

/-- The expansion of the Nörlund polynomial in the binomial polynomials:
`B_n^{(x)} = n! ∑_{k ≤ n} (x choose k) [tⁿ] (t/(eᵗ - 1) - 1)ᵏ`. -/
private theorem norlundPolynomial_eq_sum (n : ℕ) :
    norlundPolynomial n = (n ! : Polynomial ℚ) * ∑ k ∈ range (n + 1),
      Ring.choose (Polynomial.X : Polynomial ℚ) k *
        Polynomial.C (coeff n ((bernoulliPowerSeries ℚ - 1) ^ k)) := by
  have hF := constantCoeff_bernoulliPowerSeries (Polynomial ℚ)
  have hmap : bernoulliPowerSeries (Polynomial ℚ) - 1 =
      map Polynomial.C (bernoulliPowerSeries ℚ - 1) := by
    rw [map_sub, map_one, map_bernoulliPowerSeries]
  rw [norlundPolynomial_def, binomialPow_def, coeff_subst' (HasSubst.sub_one hF)]
  congr 1
  rw [finsum_eq_sum_of_support_subset _ (s := range (n + 1)) fun k hk ↦ ?_]
  · refine sum_congr rfl fun k _ ↦ ?_
    rw [binomialSeries_coeff, hmap, ← map_pow, coeff_map, smul_eq_mul, Algebra.smul_def,
      Algebra.algebraMap_self, RingHom.id_apply, mul_one]
  · rw [coe_range, Set.mem_Iio, Nat.lt_succ_iff]
    by_contra! hlt
    refine hk ?_
    beta_reduce
    rw [hmap, ← map_pow, coeff_map, coeff_bernoulliPowerSeries_sub_one_pow_eq_zero hlt, map_zero,
      smul_zero]

/-- The binomial polynomial `(X choose k)` over `ℚ` is `X (X - 1) ⋯ (X - k + 1) / k!`. -/
private theorem ringChoose_X_eq (k : ℕ) :
    Ring.choose (Polynomial.X : Polynomial ℚ) k =
      Polynomial.C (k ! : ℚ)⁻¹ * descPochhammer ℚ k := by
  have h := Ring.descPochhammer_eq_factorial_smul_choose (Polynomial.X : Polynomial ℚ) k
  rw [← Polynomial.eval₂_smulOneHom_eq_smeval, RingHom.eq_intCast' RingHom.smulOneHom] at h
  have hX : (Polynomial.X : Polynomial ℚ) = (Polynomial.mapRingHom (Int.castRingHom ℚ))
      Polynomial.X := by
    simp only [Polynomial.coe_mapRingHom, Polynomial.map_X]
  rw [hX, Polynomial.eval₂_intCastRingHom_X] at h
  simp only [Polynomial.coe_mapRingHom, descPochhammer_map, Polynomial.map_X] at h
  rw [h, nsmul_eq_mul, ← Polynomial.C_eq_natCast, ← mul_assoc, ← Polynomial.C_mul,
    inv_mul_cancel₀ (by positivity), Polynomial.C_1, one_mul]

/-- **Degree and leading coefficient of the Nörlund polynomial**: `B_n^{(x)}` has degree `n` and
leading coefficient `(-1/2)ⁿ`. -/
theorem natDegree_norlundPolynomial (n : ℕ) :
    (norlundPolynomial n).natDegree = n ∧ (norlundPolynomial n).leadingCoeff = (-1 / 2) ^ n := by
  have hdeg (k : ℕ) : (Ring.choose (Polynomial.X : Polynomial ℚ) k).degree = k := by
    rw [ringChoose_X_eq, Polynomial.degree_C_mul (by positivity),
      Polynomial.degree_eq_natDegree (monic_descPochhammer (R := ℚ) k).ne_zero,
      descPochhammer_natDegree]
  have hlc : (Ring.choose (Polynomial.X : Polynomial ℚ) n).leadingCoeff = (n ! : ℚ)⁻¹ := by
    rw [ringChoose_X_eq, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      (monic_descPochhammer (R := ℚ) n).leadingCoeff, mul_one]
  -- The terms `k < n` of the binomial expansion have degree less than `n`.
  have hlow : (∑ k ∈ range n, Ring.choose (Polynomial.X : Polynomial ℚ) k *
      Polynomial.C (coeff n ((bernoulliPowerSeries ℚ - 1) ^ k))).degree < (n : WithBot ℕ) := by
    refine (Polynomial.degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr
      fun k hk ↦ (Polynomial.degree_mul_le _ _).trans_lt ?_)
    rw [hdeg]
    refine (add_le_add_right Polynomial.degree_C_le _).trans_lt ?_
    rw [add_zero]
    exact Nat.cast_lt.mpr (mem_range.mp hk)
  have hc : ((-1 / 2 : ℚ) ^ n) ≠ 0 := pow_ne_zero _ (by norm_num)
  have htop : (Ring.choose (Polynomial.X : Polynomial ℚ) n *
      Polynomial.C ((-1 / 2 : ℚ) ^ n)).degree = n := by
    rw [Polynomial.degree_mul_C hc, hdeg]
  have hlt := hlow.trans_eq htop.symm
  have hfac : ((n ! : ℚ)) ≠ 0 := by positivity
  rw [norlundPolynomial_eq_sum, sum_range_succ, coeff_bernoulliPowerSeries_sub_one_pow_self,
    ← Polynomial.C_eq_natCast, Polynomial.natDegree_C_mul hfac, Polynomial.leadingCoeff_mul,
    Polynomial.leadingCoeff_C, Polynomial.natDegree_add_eq_right_of_degree_lt hlt,
    Polynomial.leadingCoeff_add_of_degree_lt hlt, Polynomial.natDegree_mul_C hc,
    Polynomial.natDegree_eq_of_degree_eq_some (hdeg n), Polynomial.leadingCoeff_mul,
    Polynomial.leadingCoeff_C, hlc]
  exact ⟨rfl, by field_simp⟩

/-! ### Special orders -/

/-- **Negative integer order**: `(n + k choose k) B_n^{(-k)}(0) = S(n + k, k)`. -/
theorem choose_mul_higherOrderBernoulli_neg_natCast (n k : ℕ) :
    ((n + k).choose k : ℚ) * (higherOrderBernoulli ℚ (-(k : ℚ)) n).eval 0 =
      Nat.stirlingSecond (n + k) k := by
  have hF := constantCoeff_bernoulliPowerSeries ℚ
  -- `tᵏ F^{-k} = (eᵗ - 1)ᵏ = k! ∑ₘ S(m, k) tᵐ / m!`; compare the coefficients of `t^(n + k)`.
  have h : X ^ k * (bernoulliPowerSeries ℚ).binomialPow (-(k : ℚ)) =
      (k ! : ℚ) • egf (fun m ↦ (Nat.stirlingSecond m k : ℚ)) := by
    rw [factorial_smul_egf_stirlingSecond, ← X_mul_binomialPow_bernoulliPowerSeries_neg_one ℚ ℚ,
      mul_pow, pow_binomialPow hF]
    simp
  have hc := congrArg (coeff (n + k)) h
  rw [mul_comm, coeff_mul_X_pow, coeff_smul, coeff_egf, smul_eq_mul] at hc
  rw [higherOrderBernoulli_eval_zero, hc, Algebra.algebraMap_self, RingHom.id_apply]
  have hfac : ((n + k).choose k : ℚ) * n ! * k ! = (n + k)! := by
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial n k
  field_simp
  linear_combination (Nat.stirlingSecond (n + k) k : ℚ) * hfac

/-- **Order `n`**: `(-1)^(n - m) [n, m] = (n - 1 choose m - 1) B_{n-m}^{(n)}(0)` for `n, m ≥ 1`,
with the unsigned Stirling numbers of the first kind `[n, m]`; for `m > n` both sides vanish. -/
theorem neg_one_pow_mul_stirlingFirst_eq_higherOrderBernoulli {n m : ℕ} (hm : 1 ≤ m)
    (hn : n ≠ 0) :
    (-1 : ℚ) ^ (n - m) * Nat.stirlingFirst n m =
      ((n - 1).choose (m - 1) : ℚ) * (higherOrderBernoulli ℚ (n : ℚ) (n - m)).eval 0 := by
  -- For `m > n` both sides vanish.
  rcases lt_or_ge n m with hnm | hmn
  · rw [Nat.stirlingFirst_eq_zero_of_lt hnm, Nat.choose_eq_zero_of_lt (by omega)]
    simp
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_iff_ne_zero.mpr hn)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hm
  -- `X B_p^{(p+1)} = X (X - 1) ⋯ (X - p)` is the falling factorial, with coefficients
  -- `s(p + 1, m)`.
  have h := congrArg (fun q : Polynomial ℚ ↦ q.coeff (j + 1)) (descPochhammer_succ_left ℚ p)
  simp only [coeff_descPochhammer, signedStirlingFirst_def, Polynomial.coeff_X_mul,
    ← Nat.higherOrderBernoulli_natCast_succ_self, coeff_higherOrderBernoulli] at h
  rw [ite_eq_left (show j ≤ p by omega), show p + 1 - (j + 1) = p - j by omega] at h
  rw [Nat.add_sub_cancel, Nat.add_sub_cancel, show p + 1 - (j + 1) = p - j by omega]
  exact_mod_cast h

/-- **Harmonic numbers**: `Hₙ = (-1)^(n-1)/(n-1)! · B_{n-1}^{(n+1)}(0)` for `n ≥ 1`. -/
theorem harmonic_eq_higherOrderBernoulli {n : ℕ} (hn : n ≠ 0) :
    harmonic n = (-1) ^ (n - 1) / (n - 1)! *
      (higherOrderBernoulli ℚ ((n + 1 : ℕ) : ℚ) (n - 1)).eval 0 := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_iff_ne_zero.mpr hn)
  have h := neg_one_pow_mul_stirlingFirst_eq_higherOrderBernoulli (n := p + 2) (m := 2)
    (by omega) (by omega)
  rw [Nat.stirlingFirst_succ_two, show p + 2 - 2 = p by omega, show p + 2 - 1 = p + 1 by omega,
    Nat.choose_one_right, Nat.factorial_succ, Nat.cast_mul] at h
  have hp : ((p + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hB : (higherOrderBernoulli ℚ ((p + 2 : ℕ) : ℚ) p).eval 0 =
      (-1) ^ p * p ! * harmonic (p + 1) := mul_left_cancel₀ hp (by rw [← h]; ring)
  have hsq : ((-1 : ℚ) ^ p) * (-1) ^ p = 1 := by rw [← mul_pow]; simp
  have hf : (p ! : ℚ) ≠ 0 := by positivity
  rw [show p + 1 - 1 = p by omega, show p + 1 + 1 = p + 2 from rfl, hB]
  calc harmonic (p + 1) = ((-1) ^ p * (-1) ^ p) * (p ! / p !) * harmonic (p + 1) := by
        rw [hsq, div_self hf, one_mul, one_mul]
    _ = _ := by ring

/-! ### The Bernoulli numbers through the Stirling numbers of the second kind -/

/-- **The Bernoulli numbers through the Stirling numbers of the second kind**:
`Bₙ = ∑_{k ≤ n} (-1)ᵏ (n + 1 choose k + 1) S(n + k, k) / (n + k choose k)`. -/
theorem bernoulli_eq_sum_stirlingSecond_div_choose (n : ℕ) :
    bernoulli n = ∑ k ∈ range (n + 1),
      (-1) ^ k * ((n + 1).choose (k + 1) : ℚ) * Nat.stirlingSecond (n + k) k /
        (n + k).choose k := by
  -- The `(n + 1)`-st forward difference of `B_n^{(x)}` at `x = -n` vanishes.
  have h := congrFun (Polynomial.fwdDiff_iter_degree_add_one_eq_zero (norlundPolynomial n))
    (-(n : ℚ))
  rw [(natDegree_norlundPolynomial n).1, fwdDiff_iter_eq_sum_shift, sum_range_succ,
    Pi.zero_apply, Nat.sub_self, pow_zero, one_mul, Nat.choose_self, Nat.cast_one, one_smul,
    nsmul_one, Nat.cast_add_one, neg_add_cancel_left, ← Polynomial.coe_aeval_eq_eval,
    aeval_norlundPolynomial, Nat.higherOrderBernoulli_one, Polynomial.eval_map,
    Algebra.algebraMap_self, Polynomial.eval₂_id, Polynomial.bernoulli_eval_zero] at h
  rw [eq_neg_of_add_eq_zero_right h, ← sum_range_reflect, ← sum_neg_distrib]
  refine sum_congr rfl fun k hk ↦ ?_
  have hk' := mem_range.mp hk
  have hchoose : ((n + k).choose k : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
  have harg : -(n : ℚ) + ((n - k : ℕ) : ℚ) = -(k : ℚ) := by
    push_cast [Nat.cast_sub (show k ≤ n by omega)]
    ring
  rw [show n + 1 - 1 - k = n - k by omega, nsmul_one, ← Polynomial.coe_aeval_eq_eval,
    aeval_norlundPolynomial, harg, eq_div_iff hchoose,
    ← choose_mul_higherOrderBernoulli_neg_natCast, show n + 1 - (n - k) = k + 1 by omega,
    Nat.choose_symm_of_eq_add (show n + 1 = n - k + (k + 1) by omega), zsmul_eq_mul]
  push_cast
  ring

end TauCeti
