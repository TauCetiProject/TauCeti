/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.Parabolic.DiscontinuousTimeStep
public import TauCeti.RingTheory.PowerSeries.Exp.Trunc
import TauCeti.Analysis.SpecialFunctions.Exp.Taylor
import TauCeti.MeasureTheory.Integral.IntervalIntegral.CauchySchwarz
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial

/-!
# Nodal superconvergence of the scalar discontinuous Galerkin step

For the scalar heat equation on the unit time interval, the discontinuous Galerkin approximation
of degree less than `q` has error bounded by `C z^q` in the integral norm and by
`C z^(2q)` at the right endpoint, both for `z ≥ 0`. The latter is a scalar local error estimate
underlying nodal superconvergence in time.

The proof first compares the trial polynomial with the Taylor polynomial of the exact solution.
The residual of that Taylor polynomial is a fixed monomial times a scalar of order `z^q`.
The energy identity controls the response to this residual by comparison with the dG form
at parameter zero. Testing the error equation with the Taylor polynomial of the adjoint
exponential then yields another factor of `z^q` at the endpoint.

## References

* V. Thomée, *Galerkin Finite Element Methods for Parabolic Problems*, 2nd ed., Springer, 2006,
  Chapter 12, especially the duality argument of Theorem 12.3, pp. 211–213.
* The scalar endpoint estimate is also stated in the prior formalization
  [lean-NASC](https://github.com/bjbraams/lean-NASC), in `NASC/TimeDependentGalerkin.lean`
  at commit `92a6dba`.
-/

public section

noncomputable section

open Polynomial Set MeasureTheory

namespace TauCeti

/-- For nonnegative `z`, solving the dG variational equation with right-hand side
`p ↦ B₀(D,p)` does not increase the squared integral norm of the polynomial `D`,
provided both polynomials have degree less than `q`. -/
theorem integral_eval_sq_le_of_forall_dgHeatForm_eq {q : ℕ} {z : ℝ} (hz : 0 ≤ z)
    {W D : ℝ[X]} (hW : W.natDegree < q) (hD : D.natDegree < q)
    (h : ∀ p : ℝ[X], p.natDegree < q → dgHeatForm z W p = dgHeatForm 0 D p) :
    (∫ t in (0 : ℝ)..1, W.eval t ^ 2) ≤ ∫ t in (0 : ℝ)..1, D.eval t ^ 2 := by
  rcases eq_or_lt_of_le hz with hz | hz
  · subst z
    have heq : W = D := sub_eq_zero.1 (eq_zero_of_forall_dgHeatForm_eq_zero le_rfl
      ((natDegree_sub_le W D).trans_lt (max_lt hW hD)) fun p hp ↦ by
        rw [map_sub, LinearMap.sub_apply, h p hp, sub_self])
    rw [heq]
  let E := W - D
  have hE : E.natDegree < q := (natDegree_sub_le W D).trans_lt (max_lt hW hD)
  have hB : dgHeatForm z E E = -(z * ∫ t in (0 : ℝ)..1, D.eval t * E.eval t) := by
    calc
      dgHeatForm z E E = dgHeatForm z W E - dgHeatForm z D E := by
        simp only [E, map_sub, LinearMap.sub_apply]
        ring
      _ = _ := by rw [h E hE, dgHeatForm_eq_dgHeatForm_zero_add z D E]; ring
  rw [dgHeatForm_self] at hB
  have hmass : (∫ t in (0 : ℝ)..1, E.eval t ^ 2) +
      (∫ t in (0 : ℝ)..1, D.eval t * E.eval t) ≤ 0 := by
    apply nonpos_of_mul_nonpos_left _ hz
    nlinarith [sq_nonneg (E.eval 1), sq_nonneg (E.eval 0)]
  have hsq : (∫ t in (0 : ℝ)..1, W.eval t ^ 2) =
      (∫ t in (0 : ℝ)..1, E.eval t ^ 2) +
        2 * (∫ t in (0 : ℝ)..1, D.eval t * E.eval t) +
        (∫ t in (0 : ℝ)..1, D.eval t ^ 2) := by
    calc
      _ = ∫ t in (0 : ℝ)..1, (E.eval t ^ 2 + 2 * (D.eval t * E.eval t)) + D.eval t ^ 2 := by
        apply intervalIntegral.integral_congr
        intro t _
        simp only [E, eval_sub]
        ring
      _ = _ := by
        rw [intervalIntegral.integral_add
          (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _),
          intervalIntegral.integral_add
          (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _),
          intervalIntegral.integral_const_mul]
  have hnon := intervalIntegral.integral_nonneg (μ := volume) zero_le_one
    (f := fun t ↦ E.eval t ^ 2) (fun _ _ ↦ sq_nonneg _)
  linarith

/-- For a dG step of order `q` and a test polynomial `p` of degree below `q`, the
endpoint error times `p(1)` equals the integral of the error against `p' - z p`. -/
theorem IsDGHeatStep.sub_exp_mul_eval_one_eq_integral {q : ℕ} {z : ℝ} {U p : ℝ[X]}
    (hU : IsDGHeatStep q z U) (hp : p.natDegree < q) :
    (U.eval 1 - Real.exp (-z)) * p.eval 1 =
      ∫ t in (0 : ℝ)..1, (U.eval t - Real.exp (-z * t)) *
        (p.derivative.eval t - z * p.eval t) := by
  have hstep := (isDGHeatStep_iff.1 hU).2 p hp
  have hdiff (t : ℝ) : HasDerivAt
      (fun t ↦ (U.eval t - Real.exp (-z * t)) * p.eval t)
      ((U.derivative.eval t + z * U.eval t) * p.eval t +
        (U.eval t - Real.exp (-z * t)) * (p.derivative.eval t - z * p.eval t)) t := by
    have he := ((hasDerivAt_id t).const_mul (-z)).exp
    convert ((U.hasDerivAt t).sub he).mul (p.hasDerivAt t) using 1
    · funext x
      simp only [Pi.mul_apply, Pi.sub_apply, id_eq]
    · simp only [Pi.sub_apply, id_eq, mul_one]
      ring
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (fun t _ ↦ hdiff t) (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_add
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)] at hFTC
  simp only [mul_zero, Real.exp_zero, mul_one] at hFTC
  linarith

/-- The dG form applied to the Taylor polynomial of `exp (-z X)` of degree at most `n`
equals `p(0)` minus the residual coefficient `(-z)^(n+1)/n!` times the moment against `t^n`. -/
theorem dgHeatForm_trunc_rescale_exp_neg (z : ℝ) (n : ℕ) (p : ℝ[X]) :
    dgHeatForm z (PowerSeries.trunc (n + 1) (PowerSeries.rescale (-z) (PowerSeries.exp ℝ))) p =
      p.eval 0 - ((-z) ^ (n + 1) / n.factorial) * ∫ t in (0 : ℝ)..1, t ^ n * p.eval t := by
  rw [dgHeatForm_apply, PowerSeries.eval_zero_trunc_rescale_exp, one_mul]
  have hres (t : ℝ) := PowerSeries.eval_derivative_sub_mul_trunc_rescale_exp (-z) t n
  simp only [neg_mul, sub_neg_eq_add, one_div, map_inv₀, map_natCast] at hres
  rw [intervalIntegral.integral_congr
      (g := fun t ↦ -((-z) ^ (n + 1) / n.factorial) * (t ^ n * p.eval t)) (fun t _ ↦ by
        rw [hres t]
        ring),
    intervalIntegral.integral_const_mul]
  ring

/-- For `z ≥ 0`, the integral of the absolute difference between the dG solution of order
`n + 1` and the degree-`n` Taylor polynomial is bounded by `z^(n+1) √(∫ D²)`, where `D`
has degree less than `n + 1` and solves the zero-parameter variational equation with right-hand
side `p ↦ ∫ t^n p`. -/
private theorem integral_abs_sub_taylor_le {n : ℕ} {z : ℝ} (hz : 0 ≤ z) {U D : ℝ[X]}
    (hU : IsDGHeatStep (n + 1) z U) (hD : D.natDegree < n + 1)
    (hm : ∀ p : ℝ[X], p.natDegree < n + 1 →
      dgHeatForm 0 D p = ∫ t in (0 : ℝ)..1, t ^ n * p.eval t) :
    (∫ t in (0 : ℝ)..1, |U.eval t -
      (PowerSeries.trunc (n + 1) (PowerSeries.rescale (-z) (PowerSeries.exp ℝ))).eval t|) ≤
      z ^ (n + 1) * √(∫ t in (0 : ℝ)..1, D.eval t ^ 2) := by
  let T := PowerSeries.trunc (n + 1) (PowerSeries.rescale (-z) (PowerSeries.exp ℝ))
  let a : ℝ := (-z) ^ (n + 1) / n.factorial
  have hW : (U - T).natDegree < n + 1 := (natDegree_sub_le U T).trans_lt
    (max_lt (isDGHeatStep_iff.1 hU).1 (PowerSeries.natDegree_trunc_lt _ _))
  have hD' : (a • D).natDegree < n + 1 := (natDegree_smul_le a D).trans_lt hD
  have hsq := integral_eval_sq_le_of_forall_dgHeatForm_eq hz hW hD' (fun p hp ↦ by
    simp only [T, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      (isDGHeatStep_iff_dgHeatForm.1 hU).2 p hp, dgHeatForm_trunc_rescale_exp_neg, hm p hp, a]
    ring)
  simp only [eval_sub, eval_smul, smul_eq_mul, mul_pow,
    intervalIntegral.integral_const_mul] at hsq
  have ha : |a| ≤ z ^ (n + 1) := by
    simp only [a, abs_div, abs_pow, abs_neg, abs_of_nonneg hz,
      abs_of_nonneg (Nat.cast_nonneg n.factorial : (0 : ℝ) ≤ n.factorial)]
    exact div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos n)
  calc
    _ ≤ √(∫ t in (0 : ℝ)..1, (U.eval t - T.eval t) ^ 2) := by
      simpa only [sub_zero, Real.sqrt_one, one_mul, sq_abs, T] using
        integral_le_sqrt_mul_sqrt_integral_sq zero_le_one
          (g := fun t ↦ |U.eval t - T.eval t|) (Continuous.intervalIntegrable (by fun_prop) _ _)
    _ ≤ √(a ^ 2 * ∫ t in (0 : ℝ)..1, D.eval t ^ 2) := Real.sqrt_le_sqrt hsq
    _ = |a| * √(∫ t in (0 : ℝ)..1, D.eval t ^ 2) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
    _ ≤ _ := mul_le_mul_of_nonneg_right ha (Real.sqrt_nonneg _)

/-- For every order `q`, the integral of the absolute error of the scalar dG step on
the unit interval is at most a constant depending only on `q` times `z^q`, for `z ≥ 0`. -/
theorem exists_integral_abs_dgHeatStep_error_le_pow (q : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ≥ 0, ∀ U : ℝ[X], IsDGHeatStep q z U →
      (∫ t in (0 : ℝ)..1, |U.eval t - Real.exp (-z * t)|) ≤ C * z ^ q := by
  cases q with
  | zero =>
      exact ⟨0, le_rfl, fun z _ U hU ↦ (Nat.not_lt_zero _ (isDGHeatStep_iff.1 hU).1).elim⟩
  | succ n =>
      obtain ⟨D, hD, _⟩ := existsUnique_dgHeatForm_eq (q := n + 1) (by omega) le_rfl
        (dgHeatForm 1 (X ^ n) - dgHeatForm 0 (X ^ n))
      have hm (p : ℝ[X]) (hp : p.natDegree < n + 1) :
          dgHeatForm 0 D p = ∫ t in (0 : ℝ)..1, t ^ n * p.eval t := by
        rw [hD.2 p hp, LinearMap.sub_apply, dgHeatForm_eq_dgHeatForm_zero_add 1]
        simp only [eval_pow, eval_X, one_mul, add_sub_cancel_left]
      refine ⟨√(∫ t in (0 : ℝ)..1, D.eval t ^ 2) + 1, by positivity, ?_⟩
      intro z hz U hU
      let T := PowerSeries.trunc (n + 1) (PowerSeries.rescale (-z) (PowerSeries.exp ℝ))
      have htay (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
          |T.eval t - Real.exp (-z * t)| ≤ z ^ (n + 1) := by
        rw [abs_sub_comm]
        calc
          _ ≤ |-z * t| ^ (n + 1) / (n + 1).factorial := by
            simpa only [T, PowerSeries.eval_trunc_rescale_exp, one_div, map_inv₀, map_natCast,
              inv_mul_eq_div] using Real.abs_exp_sub_sum_range_succ_le_of_nonpos n
                (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hz) ht.1)
          _ ≤ |-z * t| ^ (n + 1) :=
            div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos (n + 1))
          _ ≤ z ^ (n + 1) := by
            simp only [abs_mul, abs_neg, abs_of_nonneg hz, abs_of_nonneg ht.1]
            exact pow_le_pow_left₀ (mul_nonneg hz ht.1) (mul_le_of_le_one_right hz ht.2) _
      calc
        _ ≤ ∫ t in (0 : ℝ)..1, |U.eval t - T.eval t| + z ^ (n + 1) :=
          intervalIntegral.integral_mono_on zero_le_one
            (Continuous.intervalIntegrable (by fun_prop) 0 1)
            (Continuous.intervalIntegrable (by fun_prop) 0 1)
            fun t ht ↦ (abs_sub_le (U.eval t) (T.eval t) (Real.exp (-z * t))).trans
              (add_le_add_right (htay t ht) _)
        _ = (∫ t in (0 : ℝ)..1, |U.eval t - T.eval t|) + z ^ (n + 1) := by
          rw [intervalIntegral.integral_add
            (Continuous.intervalIntegrable (by fun_prop) 0 1) intervalIntegrable_const]
          simp
        _ ≤ _ := by
          have hb := integral_abs_sub_taylor_le hz hU hD.1 hm
          simp only [T]
          nlinarith only [hb]

/-- **Scalar nodal superconvergence.** For every order `q`, the error at the right endpoint of a
scalar dG step is at most `C z^(2q)` for `z ≥ 0`, with `C` depending only on `q`. -/
theorem exists_dgHeatStep_error_le_pow (q : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ≥ 0, ∀ U : ℝ[X], IsDGHeatStep q z U →
      |U.eval 1 - Real.exp (-z)| ≤ C * z ^ (2 * q) := by
  obtain ⟨C, hC, herror⟩ := exists_integral_abs_dgHeatStep_error_le_pow q
  refine ⟨C, hC, fun z hz U hU ↦ ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by
    have := (isDGHeatStep_iff.1 hU).1
    omega : q ≠ 0)
  let p := PowerSeries.trunc (n + 1) (PowerSeries.rescale z (PowerSeries.exp ℝ))
  have hp : p.natDegree < n + 1 := PowerSeries.natDegree_trunc_lt _ _
  have hp1 : 1 ≤ p.eval 1 := by
    simpa only [p] using PowerSeries.one_le_eval_trunc_rescale_exp
      (z := z) (t := 1) (by positivity) n
  have hres (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      |p.derivative.eval t - z * p.eval t| ≤ z ^ (n + 1) := by
    simpa only [p, abs_of_nonneg hz] using
      PowerSeries.abs_eval_derivative_sub_mul_trunc_rescale_exp_le z
        ((abs_of_nonneg ht.1).trans_le ht.2) n
  calc
    |U.eval 1 - Real.exp (-z)| ≤ |(U.eval 1 - Real.exp (-z)) * p.eval 1| := by
      rw [abs_mul, abs_of_nonneg (zero_le_one.trans hp1)]
      exact le_mul_of_one_le_right (abs_nonneg _) hp1
    _ = |∫ t in (0 : ℝ)..1, (U.eval t - Real.exp (-z * t)) *
        (p.derivative.eval t - z * p.eval t)| := by
      rw [IsDGHeatStep.sub_exp_mul_eval_one_eq_integral hU hp]
    _ ≤ ∫ t in (0 : ℝ)..1, |(U.eval t - Real.exp (-z * t)) *
        (p.derivative.eval t - z * p.eval t)| :=
      intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ t in (0 : ℝ)..1, z ^ (n + 1) * |U.eval t - Real.exp (-z * t)| :=
      intervalIntegral.integral_mono_on zero_le_one
        (Continuous.intervalIntegrable (by fun_prop) 0 1)
        (Continuous.intervalIntegrable (by fun_prop) 0 1) fun t ht ↦ by
          rw [abs_mul, mul_comm (z ^ (n + 1))]
          gcongr
          exact hres t ht
    _ = z ^ (n + 1) * ∫ t in (0 : ℝ)..1, |U.eval t - Real.exp (-z * t)| :=
      intervalIntegral.integral_const_mul _ _
    _ ≤ z ^ (n + 1) * (C * z ^ (n + 1)) :=
      mul_le_mul_of_nonneg_left (herror z hz U hU) (by positivity)
    _ = C * z ^ (2 * (n + 1)) := by rw [two_mul, pow_add]; ring

end TauCeti
