/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import TauCeti.Analysis.SpecialFunctions.Exp.Pade.Basic
import TauCeti.Analysis.Analytic.Order
import TauCeti.RingTheory.PowerSeries.Derivative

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

* `TauCeti.coeff_padeDen_mul_exp`: the coefficient of `X^(k+m+1)` in `Q · exp` is `C`.
* `TauCeti.expPade_degrees_and_error`: the degrees and the leading error term.
* `TauCeti.eq_C_mul_padeNum_and_eq_C_mul_padeDen`: uniqueness up to a factor, for the formal
  order condition.
* `Polynomial.isBigO_eval_sub_exp_mul_eval_iff_X_pow_dvd`: the analytic order condition
  `P(z) - e^z Q(z) = O(zⁿ)` is the formal one.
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
    simp [mul_assoc, PowerSeries.coeff_X_pow_mul']
  rw [ha, hrhs, ham, coeff_padeDen_self, PowerSeries.coeff_iterate_derivative_eq_descFactorial,
    show m + (k + 1) = k + m + 1 by omega] at hd
  have hfac : (m.factorial : ℂ) * (k + m + 1).descFactorial (k + 1) = (k + m + 1).factorial := by
    have h := Nat.factorial_mul_descFactorial (by omega : k + 1 ≤ k + m + 1)
    rw [(by omega : k + m + 1 - (k + 1) = m)] at h
    exact_mod_cast h
  have hN : ((k + m).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (k + m).factorial_ne_zero
  have hN1 : ((k + m + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (k + m + 1).factorial_ne_zero
  rw [eq_div_iff hN] at hd
  rw [expPadeErrorConst_def, eq_div_iff (mul_ne_zero hN hN1), ← hfac]
  linear_combination (m.factorial : ℂ) * hd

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
      simp [c, hnum, mul_comm (PowerSeries.exp ℂ), coeff_padeDen_mul_exp]
  have hO := (analyticAt_eval_mul_exp_sub_eval _ _ 0).natCast_le_analyticOrderAt_iff_isBigO.1
    ((natCast_le_analyticOrderAt_iff_X_pow_dvd _ _ _).2 hdvd)
  refine hO.neg_left.congr (fun z ↦ ?_) fun z ↦ by rw [sub_zero]
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
  ring

/-! ### Uniqueness without normalization -/

/-- **Uniqueness up to a factor, formally**: if `deg p ≤ k`, `deg q ≤ m` and `X^(k+m+1)` divides
`p - exp · q`, then `p = q(0) p_km` and `q = q(0) q_km`. -/
theorem eq_C_mul_padeNum_and_eq_C_mul_padeDen {k m : ℕ} {p q : ℂ[X]}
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

/-- `P(z) - e^z Q(z) = O(zⁿ)` at `0` exactly when `Xⁿ` divides the formal power series
`P - exp · Q`. -/
theorem _root_.Polynomial.isBigO_eval_sub_exp_mul_eval_iff_X_pow_dvd (P Q : ℂ[X]) (n : ℕ) :
    (fun z ↦ P.eval z - exp z * Q.eval z) =O[𝓝 0] (fun z ↦ z ^ n) ↔
      PowerSeries.X ^ n ∣ (P : PowerSeries ℂ) - PowerSeries.exp ℂ * (Q : PowerSeries ℂ) := by
  rw [← natCast_le_analyticOrderAt_iff_X_pow_dvd,
    (analyticAt_eval_mul_exp_sub_eval P Q 0).natCast_le_analyticOrderAt_iff_isBigO,
    ← isBigO_neg_left]
  simp only [neg_sub, sub_zero, mul_comm (exp _)]

/-- **Uniqueness up to a factor**: if `deg P ≤ k`, `deg Q ≤ m` and
`P(z) - e^z Q(z) = O(z^(k+m+1))` at `0`, then `P = Q(0) p_km` and `Q = Q(0) q_km`. -/
theorem eq_smul_expPade_of_isBigO {k m : ℕ} {P Q : ℂ[X]} (hP : P.natDegree ≤ k)
    (hQ : Q.natDegree ≤ m)
    (h : (fun z ↦ P.eval z - exp z * Q.eval z) =O[𝓝 0] fun z ↦ z ^ (k + m + 1)) :
    P = C (Q.eval 0) * padeNum k m ∧ Q = C (Q.eval 0) * padeDen k m :=
  eq_C_mul_padeNum_and_eq_C_mul_padeDen hP hQ
    ((isBigO_eval_sub_exp_mul_eval_iff_X_pow_dvd P Q _).1 h)

/-- The numerator and denominator of any Padé approximant of the exponential have
no common complex zero. -/
theorem eval_padeNum_ne_zero_of_eval_padeDen_eq_zero {k m : ℕ} {z : ℂ}
    (hz : (padeDen k m).eval z = 0) : (padeNum k m).eval z ≠ 0 := by
  intro hp
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  obtain ⟨p, hp'⟩ := dvd_iff_isRoot.mpr hp
  obtain ⟨q, hq'⟩ := dvd_iff_isRoot.mpr hz
  have hpn : padeNum k m ≠ 0 := by
    intro he
    simpa [he] using eval_zero_padeNum k m
  have dp := natDegree_le_of_dvd (show p ∣ padeNum k m by rw [hp']; exact dvd_mul_left _ _) hpn
  have dq := natDegree_le_of_dvd (show q ∣ padeDen k m by rw [hq']; exact dvd_mul_left _ _)
    (padeDen_ne_zero k m)
  have hu : IsUnit (↑(X - C z : ℂ[X]) : PowerSeries ℂ) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp [hz0]
  have hd := (isBakerPade_exp_padeNum_padeDen k m).X_pow_dvd
  rw [hp', hq', Polynomial.coe_mul, Polynomial.coe_mul, mul_left_comm, ← mul_sub,
    hu.dvd_mul_left] at hd
  obtain ⟨-, hq⟩ := eq_C_mul_padeNum_and_eq_C_mul_padeDen
    (dp.trans (natDegree_padeNum_le k m)) (dq.trans (natDegree_padeDen_le k m)) hd
  have he : (X - C z) * C (q.eval 0) = 1 := by
    apply mul_right_cancel₀ (padeDen_ne_zero k m)
    rw [one_mul, mul_assoc, ← hq, ← hq']
  simpa using congrArg (eval z) he

end TauCeti

end
