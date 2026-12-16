/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import TauCeti.Analysis.SpecialFunctions.Exp.Pade
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Analytic.Order
import TauCeti.RingTheory.PowerSeries.Derivative
import TauCeti.RingTheory.PowerSeries.Exp.Basic

/-!
# The leading error term of the Padé approximants of the exponential

Let `P = padeNum k m` and `Q = padeDen k m` be the numerator and the denominator of the `[k/m]`
Padé approximant of `e^z`. This file shows that their degrees are exactly `k` and `m`, and that the
error has the leading term

`P(z) - e^z Q(z) = -C z^(k+m+1) + O(z^(k+m+2))` with `C = (-1)^m k! m! / ((k + m)! (k + m + 1)!)`.

The constant comes from the derivative of order `k + 1` of `Q(z) e^z - P(z)`. It is
`a z^m e^z` for a constant `a`, which is the coefficient of `z^m` in `Q`.

The file also removes the normalization `Q(0) = 1` from the uniqueness of the Padé pair: any two
polynomials `p`, `q` of degrees at most `k` and `m` with `p(z) - e^z q(z) = O(z^(k+m+1))` are
`q(0) P` and `q(0) Q`. In particular `q(0) = 0` only for `p = q = 0`.

## Main definitions

* `TauCeti.expPadeErrorConst k m`: the constant `C`.

## Main results

* `TauCeti.natDegree_padeNum`, `TauCeti.natDegree_padeDen`: the degrees.
* `TauCeti.coeff_padeDen_mul_exp`: the coefficient of `X^(k+m+1)` in `Q · exp` is `C`.
* `TauCeti.expPade_degrees_and_error`: the degrees and the leading error term.
* `Polynomial.eq_C_mul_padeNum_and_eq_C_mul_padeDen`: uniqueness up to a factor, for the formal
  order condition.
* `TauCeti.eq_smul_expPade_of_isBigO`: uniqueness up to a factor, for the analytic order condition.

## References

* E. Hairer and G. Wanner, *Solving Ordinary Differential Equations II. Stiff and
  Differential-Algebraic Problems*, 2nd ed., Springer, 1996, Theorem IV.3.11 and (3.30),
  pp. 48–49.
-/

public section

noncomputable section

open Complex Polynomial Asymptotics Topology

namespace TauCeti

/-! ### The degrees -/

/-- The coefficient of `X^k` in `p_km` is `m! / (k + m)!`. -/
theorem coeff_padeNum_self (k m : ℕ) :
    (padeNum k m).coeff k = (m.factorial : ℂ) / (k + m).factorial := by
  have hk : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
  simp [coeff_padeNum, mul_div_mul_right _ _ hk]

/-- The coefficient of `X^m` in `q_km` is `(-1)^m k! / (k + m)!`. -/
theorem coeff_padeDen_self (k m : ℕ) :
    (padeDen k m).coeff m = (-1) ^ m * k.factorial / (k + m).factorial := by
  have hm : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 m.factorial_ne_zero
  simp only [coeff_padeDen, le_refl, ite_true, Nat.add_sub_cancel, Nat.sub_self,
    Nat.factorial_zero, Nat.cast_one, mul_one]
  rw [mul_div_mul_right _ _ hm, div_mul_eq_mul_div, mul_comm]

/-- The numerator `p_km` has degree exactly `k`. -/
@[simp]
theorem natDegree_padeNum (k m : ℕ) : (padeNum k m).natDegree = k :=
  natDegree_eq_of_le_of_coeff_ne_zero (natDegree_padeNum_le k m)
    (by simp [coeff_padeNum_self, Nat.factorial_ne_zero])

/-- The denominator `q_km` has degree exactly `m`. -/
@[simp]
theorem natDegree_padeDen (k m : ℕ) : (padeDen k m).natDegree = m :=
  natDegree_eq_of_le_of_coeff_ne_zero (natDegree_padeDen_le k m)
    (by simp [coeff_padeDen_self, Nat.factorial_ne_zero])

/-! ### The leading error term -/

/-- The error constant `(-1)^m k! m! / ((k + m)! (k + m + 1)!)` of the `[k/m]` Padé approximant of
the exponential. -/
def expPadeErrorConst (k m : ℕ) : ℂ :=
  (-1) ^ m * (k.factorial * m.factorial) / ((k + m).factorial * (k + m + 1).factorial)

/-- The defining formula of `expPadeErrorConst`. -/
theorem expPadeErrorConst_def (k m : ℕ) : expPadeErrorConst k m =
    (-1) ^ m * (k.factorial * m.factorial) / ((k + m).factorial * (k + m + 1).factorial) :=
  (rfl)

/-- The error constant is not zero. -/
theorem expPadeErrorConst_ne_zero (k m : ℕ) : expPadeErrorConst k m ≠ 0 := by
  simp [expPadeErrorConst_def, Nat.factorial_ne_zero]

/-- The coefficient of `X^(k+m+1)` in `q_km · exp` is the error constant. As `p_km` has degree `k`,
it is the first nonzero coefficient of `q_km · exp - p_km`. -/
theorem coeff_padeDen_mul_exp (k m : ℕ) :
    PowerSeries.coeff (k + m + 1) ((padeDen k m : PowerSeries ℂ) * PowerSeries.exp ℂ) =
      expPadeErrorConst k m := by
  obtain ⟨a, ha⟩ :=
    exists_expDerivFactor_eq_C_mul_X_pow_of_isBakerPade (isBakerPade_exp_padeNum_padeDen k m)
  have ham : a = (padeDen k m).coeff m := by
    -- only the summand `j = 0` of `(D + 1)^(k+1) = ∑ j, (k+1 choose j) D^j` reaches degree `m`
    have h := congrArg (fun p : ℂ[X] ↦ p.coeff m) ha
    simp only [expDerivFactor_eq_sum, finsetSum_coeff, coeff_C_mul, coeff_X_pow_self, mul_one] at h
    rw [Finset.sum_eq_single 0 (fun j _ hj ↦ ?_) (by simp)] at h
    · simpa using h.symm
    · rw [coeff_iterate_derivative, coeff_eq_zero_of_natDegree_lt, smul_zero, mul_zero]
      rw [natDegree_padeDen]
      omega
  -- the derivative of order `k + 1` of `q_km · exp` is `a X^m exp`; compare coefficients of `X^m`
  have hd := congrArg (PowerSeries.coeff m)
    (PowerSeries.iterate_derivative_coe_mul_of_derivative_eq_C_mul
      (f := PowerSeries.exp ℂ) (c := 1)
      (by rw [PowerSeries.derivative_exp, map_one, one_mul]) (padeDen k m) (k + 1))
  have hrhs : PowerSeries.coeff m (((C a * X ^ m : ℂ[X]) : PowerSeries ℂ) * PowerSeries.exp ℂ) =
      a := by
    rw [Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X, mul_assoc,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    simp
  rw [ha, hrhs, ham, coeff_padeDen_self, PowerSeries.coeff_iterate_derivative_eq_descFactorial,
    ← add_assoc, add_comm m k] at hd
  have hfac : (m.factorial : ℂ) * (k + m + 1).descFactorial (k + 1) = (k + m + 1).factorial := by
    have h := Nat.factorial_mul_descFactorial (by omega : k + 1 ≤ k + m + 1)
    rw [(by omega : k + m + 1 - (k + 1) = m)] at h
    exact_mod_cast h
  have hN : ((k + m).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (k + m).factorial_ne_zero
  have hN1 : ((k + m + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (k + m + 1).factorial_ne_zero
  rw [eq_div_iff hN] at hd
  rw [expPadeErrorConst_def, eq_div_iff (mul_ne_zero hN hN1), ← hfac]
  linear_combination (m.factorial : ℂ) * hd

/-- The function `q(z) e^z - p(z)` is analytic at `0`. -/
private theorem analyticAt_eval_mul_exp_sub_eval (p q : ℂ[X]) :
    AnalyticAt ℂ (fun z ↦ q.eval z * exp z - p.eval z) 0 :=
  ((AnalyticOnNhd.eval_polynomial q 0 trivial).mul analyticAt_cexp).sub
    (AnalyticOnNhd.eval_polynomial p 0 trivial)

/-- **Degrees and leading error term of the Padé approximants of the exponential.** The numerator
`p_km` has degree `k`, the denominator `q_km` has degree `m` and the value `1` at `0`, and
`p_km(z) - e^z q_km(z) = -C z^(k+m+1) + O(z^(k+m+2))` at `0` with `C = expPadeErrorConst k m`. -/
theorem expPade_degrees_and_error (k m : ℕ) :
    (padeNum k m).natDegree = k ∧ (padeDen k m).natDegree = m ∧ (padeDen k m).eval 0 = 1 ∧
      (fun z : ℂ ↦ (padeNum k m).eval z - exp z * (padeDen k m).eval z +
        expPadeErrorConst k m * z ^ (k + m + 1)) =O[𝓝 0] fun z ↦ z ^ (k + m + 2) := by
  refine ⟨natDegree_padeNum k m, natDegree_padeDen k m, eval_zero_padeDen k m, ?_⟩
  set c := expPadeErrorConst k m
  -- subtracting the leading term from the numerator raises the formal order by one
  have hdvd : PowerSeries.X ^ (k + m + 2) ∣
      ((padeNum k m + C c * X ^ (k + m + 1) : ℂ[X]) : PowerSeries ℂ) -
        PowerSeries.exp ℂ * (padeDen k m : PowerSeries ℂ) := by
    refine PowerSeries.X_pow_dvd_iff.2 fun n hn ↦ ?_
    have hlow := PowerSeries.X_pow_dvd_iff.1 (isBakerPade_exp_padeNum_padeDen k m).X_pow_dvd n
    rw [map_sub, Polynomial.coeff_coe] at hlow ⊢
    rw [coeff_add, coeff_C_mul_X_pow]
    rcases (Nat.lt_succ_iff.1 hn).lt_or_eq with h | rfl
    · rw [ite_eq_right h.ne, add_zero, hlow h]
    · have hnum : (padeNum k m).coeff (k + m + 1) = 0 :=
        coeff_eq_zero_of_natDegree_lt (by rw [natDegree_padeNum]; omega)
      rw [ite_eq_left rfl, hnum, zero_add, mul_comm, coeff_padeDen_mul_exp, sub_self]
  have hO := (analyticAt_eval_mul_exp_sub_eval _ _).natCast_le_analyticOrderAt_iff_isBigO.1
    ((natCast_le_analyticOrderAt_iff_X_pow_dvd _ _ _).2 hdvd)
  refine hO.neg_left.congr (fun z ↦ ?_) fun z ↦ by rw [sub_zero]
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
  ring

/-! ### Uniqueness without normalization -/

/-- **Uniqueness up to a factor, formally**: if `deg p ≤ k`, `deg q ≤ m` and `X^(k+m+1)` divides
`p - exp · q`, then `p = q(0) p_km` and `q = q(0) q_km`. -/
theorem _root_.Polynomial.eq_C_mul_padeNum_and_eq_C_mul_padeDen {k m : ℕ} {p q : ℂ[X]}
    (hp : p.natDegree ≤ k) (hq : q.natDegree ≤ m)
    (h : PowerSeries.X ^ (k + m + 1) ∣
      (p : PowerSeries ℂ) - PowerSeries.exp ℂ * (q : PowerSeries ℂ)) :
    p = C (q.eval 0) * padeNum k m ∧ q = C (q.eval 0) * padeDen k m := by
  set a := q.eval 0
  have hB := isBakerPade_exp_padeNum_padeDen k m
  -- adding the difference to the normalized pair gives another normalized pair
  have hpair : PowerSeries.IsBakerPade (PowerSeries.exp ℂ) k m
      (padeNum k m + (p - C a * padeNum k m)) (padeDen k m + (q - C a * padeDen k m)) := by
    refine PowerSeries.isBakerPade_iff.2 ⟨?_, ?_, by simp [a], ?_⟩
    · exact natDegree_add_le_of_degree_le hB.natDegree_num_le
        ((natDegree_sub_le_of_le hp ((natDegree_C_mul_le _ _).trans hB.natDegree_num_le)).trans_eq
          (max_self k))
    · exact natDegree_add_le_of_degree_le hB.natDegree_den_le
        ((natDegree_sub_le_of_le hq ((natDegree_C_mul_le _ _).trans hB.natDegree_den_le)).trans_eq
          (max_self m))
    · convert dvd_add (hB.X_pow_dvd.mul_left (1 - PowerSeries.C a)) h using 1
      push_cast
      ring
  obtain ⟨hnum, hden⟩ := hpair.eq_padeNum_and_eq_padeDen
  exact ⟨sub_eq_zero.1 (add_eq_left.1 hnum), sub_eq_zero.1 (add_eq_left.1 hden)⟩

/-- **Uniqueness up to a factor**: if `deg P ≤ k`, `deg Q ≤ m` and
`P(z) - e^z Q(z) = O(z^(k+m+1))` at `0`, then `P = Q(0) p_km` and `Q = Q(0) q_km`. -/
theorem eq_smul_expPade_of_isBigO {k m : ℕ} {P Q : ℂ[X]} (hP : P.natDegree ≤ k)
    (hQ : Q.natDegree ≤ m)
    (h : (fun z ↦ P.eval z - exp z * Q.eval z) =O[𝓝 0] fun z ↦ z ^ (k + m + 1)) :
    P = C (Q.eval 0) * padeNum k m ∧ Q = C (Q.eval 0) * padeDen k m := by
  refine eq_C_mul_padeNum_and_eq_C_mul_padeDen hP hQ
    ((natCast_le_analyticOrderAt_iff_X_pow_dvd P Q _).1 ?_)
  refine (analyticAt_eval_mul_exp_sub_eval P Q).natCast_le_analyticOrderAt_iff_isBigO.2 ?_
  exact h.neg_left.congr (fun z ↦ by ring) fun z ↦ by rw [sub_zero]

end TauCeti

end
