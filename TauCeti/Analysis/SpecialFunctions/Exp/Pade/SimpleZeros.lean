/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Wronskian
public import TauCeti.Analysis.SpecialFunctions.Exp.Pade.Error
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Radical
import TauCeti.RingTheory.Polynomial.Radical

/-!
# The zeros of the Padé approximants of the exponential are simple

Let `P` and `Q` be complex polynomials with `Q(0) ≠ 0` and `P(z) - e^z Q(z) = O(z^(n+1))` at `0`,
so that `P / Q` approximates the exponential to order `n`. Then `n` is at most the number of
distinct zeros of `P` plus the number of distinct zeros of `Q`.

The `[k/m]` Padé approximant `p_km / q_km` has order `k + m`, and its numerator and denominator have
degrees `k` and `m`. So they have `k` and `m` distinct zeros, and all of these are simple.

The order bound is proved without order stars, for formal power series over a field that is a
`ℚ`-algebra. If `Xⁿ⁺¹` divides `P - exp · Q`, then `Xⁿ` divides the polynomial
`W = P Q' - P' Q + P Q`, whose degree is `deg P + deg Q`. A zero of `P` or `Q` of multiplicity
`μ` is a zero of `W` of multiplicity at least `μ - 1`, and it is not `0`. Comparing degrees gives
the bound.

## Main results

* `Polynomial.X_pow_dvd_wronskian_add_mul_of_X_pow_succ_dvd`: the order condition for `P` and `Q`
  as a divisibility of the polynomial `P Q' - P' Q + P Q`.
* `Polynomial.le_natDegree_radical_add_natDegree_radical_of_X_pow_succ_dvd`: the order bound, with
  the degree of the radical as the number of distinct zeros.
* `Polynomial.le_card_roots_add_card_roots_of_isBigO`: the order bound for complex polynomials.
* `TauCeti.squarefree_expPade`: `p_km` and `q_km` are squarefree.
* `TauCeti.card_roots_toFinset_padeNum`, `TauCeti.card_roots_toFinset_padeDen`: they have `k` and
  `m` distinct zeros.

## References

* E. Hairer and G. Wanner, *Solving Ordinary Differential Equations II. Stiff and
  Differential-Algebraic Problems*, 2nd ed., Springer, 1996, Theorems IV.4.11 and IV.4.12,
  pp. 57–58.
-/

public section

open Asymptotics Polynomial Topology UniqueFactorizationMonoid

namespace Polynomial

/-- If `Xⁿ⁺¹` divides the formal power series `P - exp · Q`, then `Xⁿ` divides the polynomial
`P Q' - P' Q + P Q`. -/
theorem X_pow_dvd_wronskian_add_mul_of_X_pow_succ_dvd {A : Type*} [CommRing A] [Algebra ℚ A]
    {P Q : A[X]} {n : ℕ}
    (h : PowerSeries.X ^ (n + 1) ∣ (P : PowerSeries A) - PowerSeries.exp A * (Q : PowerSeries A)) :
    X ^ n ∣ wronskian P Q + P * Q := by
  set F : PowerSeries A := (P : PowerSeries A) - PowerSeries.exp A * (Q : PowerSeries A) with hF
  have hF' : PowerSeries.X ^ n ∣ PowerSeries.derivative F :=
    PowerSeries.X_pow_dvd_iff.2 fun i hi ↦ by
      rw [PowerSeries.coeff_derivative, PowerSeries.X_pow_dvd_iff.1 h (i + 1) (by omega), zero_mul]
  -- `P Q' - P' Q + P Q = F Q' + (F - F') Q` for `F = P - exp · Q`.
  have key : ((wronskian P Q + P * Q : A[X]) : PowerSeries A) =
      F * (derivative Q : A[X]) + (F - PowerSeries.derivative F) * Q := by
    simp only [hF, wronskian, map_sub, Derivation.leibniz, PowerSeries.derivative_exp,
      PowerSeries.derivative_coe, smul_eq_mul]
    push_cast
    ring
  have hF0 : PowerSeries.X ^ n ∣ F := (pow_dvd_pow _ n.le_succ).trans h
  have hW := key ▸ (hF0.mul_right ((derivative Q : A[X]) : PowerSeries A)).add
    ((hF0.sub hF').mul_right (Q : PowerSeries A))
  refine X_pow_dvd_iff.2 fun i hi ↦ ?_
  rw [← coeff_coe]
  exact PowerSeries.X_pow_dvd_iff.1 hW i hi

/-- **The order bound, formally.** Let `P` and `Q` be polynomials over a field that is a
`ℚ`-algebra, with `Q(0) ≠ 0`. If `Xⁿ⁺¹` divides the formal power series `P - exp · Q`, then `n` is
at most the sum of the degrees of the radicals of `P` and `Q`. -/
theorem le_natDegree_radical_add_natDegree_radical_of_X_pow_succ_dvd {K : Type*} [Field K]
    [Algebra ℚ K] [DecidableEq K] {P Q : K[X]} {n : ℕ} (hQ : Q.eval 0 ≠ 0)
    (h : PowerSeries.X ^ (n + 1) ∣ (P : PowerSeries K) - PowerSeries.exp K * (Q : PowerSeries K)) :
    n ≤ (radical P).natDegree + (radical Q).natDegree := by
  have hP : P.eval 0 = Q.eval 0 := by
    have h0 := PowerSeries.X_pow_dvd_iff.1 h 0 n.succ_pos
    simpa [sub_eq_zero, coeff_zero_eq_eval_zero] using h0
  have hQ0 : Q ≠ 0 := by rintro rfl; simp at hQ
  have hP0 : P ≠ 0 := by rintro rfl; simp [← hP] at hQ
  -- `W = P Q' - P' Q + P Q` has degree `deg P + deg Q`.
  have hdeg : (wronskian P Q + P * Q).degree = (P * Q).degree :=
    degree_add_eq_right_of_degree_lt (by simpa using degree_wronskian_lt_add hP0 hQ0)
  have hPQ : P * Q ≠ 0 := mul_ne_zero hP0 hQ0
  have hW0 : wronskian P Q + P * Q ≠ 0 := fun h0 ↦ hPQ (by simpa [h0] using hdeg.symm)
  -- `W` is divisible by `Xⁿ` and by the repeated parts of `P` and `Q`, which are prime to `X`.
  have hD : EuclideanDomain.divRadical P * EuclideanDomain.divRadical Q ∣
      wronskian P Q + P * Q := by
    have hPd := EuclideanDomain.divRadical_dvd_self P
    have hQd := EuclideanDomain.divRadical_dvd_self Q
    rw [wronskian]
    exact ((mul_dvd_mul hPd (divRadical_dvd_derivative Q)).sub
      (mul_dvd_mul (divRadical_dvd_derivative P) hQd)).add (mul_dvd_mul hPd hQd)
  have hcop : IsCoprime (X ^ n)
      (EuclideanDomain.divRadical P * EuclideanDomain.divRadical Q) := by
    refine IsCoprime.pow_left (irreducible_X.coprime_iff_not_dvd.2 fun hX ↦ ?_)
    have := hX.trans (mul_dvd_mul (EuclideanDomain.divRadical_dvd_self P)
      (EuclideanDomain.divRadical_dvd_self Q))
    rw [X_dvd_iff, coeff_zero_eq_eval_zero, eval_mul, hP] at this
    exact mul_ne_zero hQ hQ this
  have hle := natDegree_le_of_dvd
    (hcop.mul_dvd (X_pow_dvd_wronskian_add_mul_of_X_pow_succ_dvd h) hD) hW0
  rw [natDegree_eq_of_degree_eq hdeg, natDegree_mul hP0 hQ0,
    natDegree_mul (pow_ne_zero _ X_ne_zero) (mul_ne_zero (EuclideanDomain.divRadical_ne_zero hP0)
      (EuclideanDomain.divRadical_ne_zero hQ0)), natDegree_X_pow,
    natDegree_mul (EuclideanDomain.divRadical_ne_zero hP0)
      (EuclideanDomain.divRadical_ne_zero hQ0)] at hle
  have hsplit {R : K[X]} (hR : R ≠ 0) :
      R.natDegree = (radical R).natDegree + (EuclideanDomain.divRadical R).natDegree := by
    rw [← natDegree_mul radical_ne_zero (EuclideanDomain.divRadical_ne_zero hR),
      EuclideanDomain.radical_mul_divRadical]
  have := hsplit hP0
  have := hsplit hQ0
  omega

/-- **The order bound.** If `P` and `Q` are complex polynomials with `Q(0) ≠ 0` and
`P(z) - e^z Q(z) = O(z^(n+1))` at `0`, then `n` is at most the number of distinct zeros of `P`
plus the number of distinct zeros of `Q`. -/
theorem le_card_roots_add_card_roots_of_isBigO {P Q : ℂ[X]} {n : ℕ} (hQ : Q.eval 0 ≠ 0)
    (h : (fun z ↦ P.eval z - Complex.exp z * Q.eval z) =O[𝓝 0] fun z ↦ z ^ (n + 1)) :
    n ≤ P.roots.toFinset.card + Q.roots.toFinset.card := by
  rw [← (IsAlgClosed.splits P).natDegree_radical_eq_card_roots_toFinset,
    ← (IsAlgClosed.splits Q).natDegree_radical_eq_card_roots_toFinset]
  exact le_natDegree_radical_add_natDegree_radical_of_X_pow_succ_dvd hQ
    ((isBigO_eval_sub_exp_mul_eval_iff_X_pow_dvd P Q _).1 h)

end Polynomial

namespace TauCeti

/-- The radicals of `p_km` and `q_km` have degrees `k` and `m`. -/
private theorem natDegree_radical_padeNum_and_padeDen (k m : ℕ) :
    (radical (padeNum k m)).natDegree = k ∧ (radical (padeDen k m)).natDegree = m := by
  have hP := (natDegree_radical_le (a := padeNum k m)).trans_eq (natDegree_padeNum k m)
  have hQ := (natDegree_radical_le (a := padeDen k m)).trans_eq (natDegree_padeDen k m)
  have := le_natDegree_radical_add_natDegree_radical_of_X_pow_succ_dvd
    (P := padeNum k m) (Q := padeDen k m) (n := k + m) (by simp)
    ((natCast_le_analyticOrderAt_iff_X_pow_dvd _ _ _).1
      (le_analyticOrderAt_padeDen_mul_exp_sub_padeNum k m))
  omega

/-- **The zeros of the Padé numerator and denominator of the exponential are simple**: `p_km` and
`q_km` are squarefree. -/
theorem squarefree_expPade (k m : ℕ) :
    Squarefree (padeNum k m) ∧ Squarefree (padeDen k m) := by
  obtain ⟨hP, hQ⟩ := natDegree_radical_padeNum_and_padeDen k m
  have hP0 : padeNum k m ≠ 0 := fun h ↦ by simpa [h] using eval_zero_padeNum k m
  exact ⟨(squarefree_iff_natDegree_radical_eq hP0).2 (by rw [hP, natDegree_padeNum]),
    (squarefree_iff_natDegree_radical_eq (padeDen_ne_zero k m)).2 (by rw [hQ, natDegree_padeDen])⟩

/-- The numerator `p_km` has `k` distinct zeros. -/
@[simp]
theorem card_roots_toFinset_padeNum (k m : ℕ) : (padeNum k m).roots.toFinset.card = k := by
  rw [← (IsAlgClosed.splits _).natDegree_radical_eq_card_roots_toFinset,
    (natDegree_radical_padeNum_and_padeDen k m).1]

/-- The denominator `q_km` has `m` distinct zeros. -/
@[simp]
theorem card_roots_toFinset_padeDen (k m : ℕ) : (padeDen k m).roots.toFinset.card = m := by
  rw [← (IsAlgClosed.splits _).natDegree_radical_eq_card_roots_toFinset,
    (natDegree_radical_padeNum_and_padeDen k m).2]

end TauCeti
