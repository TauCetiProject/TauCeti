/-
Copyright (c) 2026 Matteo Cipollina and The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina, OpenAI Codex
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.Analytic.Order

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Analysis.SpecialFunctions.Complex.Log.Taylor

/-!
# Weierstrass elementary factors

The primary factor `weierstrassFactor p z` is `(1 - z)` times the exponential of the
first `p` positive logarithmic terms. Its only zero is a simple zero at one, for every genus.
The definition uses Mathlib's `Complex.logTaylor`, with an equivalent finite-sum formula.
Raising the genus by one multiplies the factor by `exp (z ^ (p + 1) / (p + 1))`
(`weierstrassFactor_succ`), and factors at opposite points pair to a factor of half the genus,
`E_p(z) * E_p(-z) = E_{p / 2}(z ^ 2)` (`weierstrassFactor_mul_weierstrassFactor_neg`). The
rescaled factor `w ↦ E_p(w / a)` vanishes exactly at a nonzero `a`, with order one there
(`analyticOrderAt_weierstrassFactor_div`).

Every genus satisfies the sharp bound `‖E_p(z) - 1‖ ≤ ‖z‖ ^ (p + 1)` on the entire closed
unit disk. Radial integration compares its derivative with a nonnegative real profile of
total mass one, including genus zero and the simple zero at one. Combined with the crude estimate
outside the disk it gives the global bound `‖E_p z‖ ≤ exp ((p + 1) * ‖z‖ ^ (p + 1))`
(`norm_weierstrassFactor_le_exp`), which controls the growth of canonical products.

Away from its zero, `E_p z` is the exponential of the Taylor remainder of `log (1 - z)` after
its first `p` terms. This gives lower bounds for `log ‖E_p z‖` of the two kinds used by
minimum-modulus estimates for canonical products: on the whole plane, `log ‖1 - z‖` minus the
size of the exponent, and on the closed half disk, `-2 * ‖z‖ ^ (p + 1)`. Conversely, on the
disk of radius `1 / 4` the factor stays away from one by a fixed fraction of `‖z‖ ^ (p + 1)`
(`pow_le_mul_norm_weierstrassFactor_sub_one`), so the sharp bound is attained up to a constant.

At genus one the factor is `(1 - z) * exp z`; its global logarithmic bounds supply the
reciprocal Gamma estimates. Pairing opposite arguments at genus one cancels the exponential
factor, giving `weierstrassFactor 1 z * weierstrassFactor 1 (-z) = 1 - z ^ 2`. The paired
rational logarithmic derivative retains this genus-one specialization.

## Provenance

The all-genus elementary-factor definition, normalization and simple-zero formalization are
adapted from Matteo Cipollina's
[PNT+ development](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/fc979d1d71a79bdcd497ee2881413224c59a46b0/PrimeNumberTheoremAnd/Mathlib/Analysis/Complex/WeierstrassFactor.lean).
The lower bounds for `log ‖E_p z‖` adapt estimates from the same file, with Mathlib's Taylor
remainder bound for the complex logarithm in place of a separate logarithmic-tail series.
The radial-profile proof of the sharp all-genus bound adapts the nonnegative-coefficient
argument of Rudin, Lemma 15.8.

## References

* W. Rudin, *Real and Complex Analysis*, 3rd ed., Lemma 15.8 (the sharp bound for every genus).
* H. Davenport, *Multiplicative Number Theory*, 3rd ed., Chapter 11 (the genus-one case).
-/

public section

open scoped BigOperators

namespace Complex

/-- The Weierstrass elementary factor of genus `p`. -/
noncomputable def weierstrassFactor (p : ℕ) (z : ℂ) : ℂ :=
  (1 - z) * exp (-logTaylor (p + 1) (-z))

/-- The primary factor in terms of Mathlib's logarithmic Taylor polynomial. -/
theorem weierstrassFactor_def (p : ℕ) (z : ℂ) :
    weierstrassFactor p z = (1 - z) * exp (-logTaylor (p + 1) (-z)) := by
  rfl

/-- The finite-sum formula for the primary factor, including the empty sum at genus zero. -/
theorem weierstrassFactor_eq_mul_exp_sum (p : ℕ) (z : ℂ) :
    weierstrassFactor p z =
      (1 - z) * exp (∑ k ∈ Finset.range p, z ^ (k + 1) / (k + 1)) := by
  rw [weierstrassFactor_def, neg_logTaylor_succ_neg_eq_sum]

/-- The genus-zero factor is linear. -/
@[simp]
theorem weierstrassFactor_zero_left (z : ℂ) : weierstrassFactor 0 z = 1 - z := by
  simp [weierstrassFactor_eq_mul_exp_sum]

/-- The genus-one factor is `(1 - z) * exp z`. -/
theorem weierstrassFactor_one_left (z : ℂ) :
    weierstrassFactor 1 z = (1 - z) * exp z := by
  simp [weierstrassFactor_eq_mul_exp_sum]

/-- Stepping from genus `p` to genus `p + 1` multiplies by `exp (z ^ (p + 1) / (p + 1))`. -/
theorem weierstrassFactor_succ (p : ℕ) (z : ℂ) :
    weierstrassFactor (p + 1) z = weierstrassFactor p z * exp (z ^ (p + 1) / (p + 1)) := by
  rw [weierstrassFactor_eq_mul_exp_sum, Finset.sum_range_succ, exp_add, ← mul_assoc,
    ← weierstrassFactor_eq_mul_exp_sum]

/-- Symmetric pairing for primary factors: `E_p(z) * E_p(-z) = E_{p / 2}(z ^ 2)`. -/
theorem weierstrassFactor_mul_weierstrassFactor_neg (p : ℕ) (z : ℂ) :
    weierstrassFactor p z * weierstrassFactor p (-z) = weierstrassFactor (p / 2) (z ^ 2) := by
  induction p with
  | zero =>
    simp only [Nat.zero_div, weierstrassFactor_zero_left]
    ring
  | succ p ih =>
    rw [weierstrassFactor_succ, weierstrassFactor_succ, mul_mul_mul_comm, ih, ← exp_add]
    rcases Nat.even_or_odd (p + 1) with ⟨k, hk⟩ | ⟨k, hk⟩
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      have hp2 : p / 2 = m := by omega
      have hsucc2 : (p + 1) / 2 = m + 1 := by omega
      have h2m : 2 * (m + 1) = p + 1 := by omega
      have heven : (-z) ^ (p + 1) = z ^ (p + 1) := Even.neg_pow ⟨m + 1, hk⟩ z
      have hterm : z ^ (p + 1) / ((p : ℂ) + 1) + (-z) ^ (p + 1) / ((p : ℂ) + 1) =
          (z ^ 2) ^ (m + 1) / ((m : ℂ) + 1) := by
        rw [heven, ← pow_mul, h2m]
        have hm0 : ((m : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero m
        have hp1 : ((p : ℂ) + 1) = 2 * ((m : ℂ) + 1) := by exact_mod_cast h2m.symm
        rw [hp1]
        field_simp
        ring
      rw [hterm, hp2, hsucc2, ← weierstrassFactor_succ]
    · have hp2 : (p + 1) / 2 = p / 2 := by omega
      have hodd : (-z) ^ (p + 1) = -(z ^ (p + 1)) := Odd.neg_pow ⟨k, hk⟩ z
      rw [hp2, hodd, neg_div, add_neg_cancel, exp_zero, mul_one]

/-- Every elementary factor is normalized to one at the origin. -/
@[simp]
theorem weierstrassFactor_zero (p : ℕ) : weierstrassFactor p 0 = 1 := by
  simp [weierstrassFactor_def, logTaylor_at_zero]

/-- Every elementary factor vanishes at one. -/
@[simp]
theorem weierstrassFactor_one (p : ℕ) : weierstrassFactor p 1 = 0 := by
  simp [weierstrassFactor_def]

/-- The only zero of any elementary factor is one. -/
@[simp]
theorem weierstrassFactor_eq_zero_iff (p : ℕ) {z : ℂ} :
    weierstrassFactor p z = 0 ↔ z = 1 := by
  rw [weierstrassFactor_def, mul_eq_zero, or_iff_left (exp_ne_zero _), sub_eq_zero]
  exact eq_comm

/-- Pairing opposite arguments at genus one cancels the exponential factor:
`E₁(z) E₁(-z) = 1 - z²`. -/
@[simp]
theorem weierstrassFactor_one_left_mul_neg (z : ℂ) :
    weierstrassFactor 1 z * weierstrassFactor 1 (-z) = 1 - z ^ 2 := by
  simpa using weierstrassFactor_mul_weierstrassFactor_neg 1 z

/-- Pairing opposite purely imaginary roots `±ρ` in the genus-one Weierstrass product cancels the
exponential factors and yields `(1 + z ^ 2 / (Im ρ) ^ 2) ^ d`. -/
theorem weierstrassFactor_one_left_inv_mul_pow_mul_neg_inv_mul_pow {ρ : ℂ} (hre : ρ.re = 0)
    (d : ℕ) (z : ℂ) :
    weierstrassFactor 1 (ρ⁻¹ * z) ^ d * weierstrassFactor 1 ((-ρ)⁻¹ * z) ^ d =
      (1 + z ^ 2 / (ρ.im : ℂ) ^ 2) ^ d := by
  have hneg : (-ρ)⁻¹ * z = -(ρ⁻¹ * z) := by rw [inv_neg, neg_mul]
  have hρ_sq : ρ ^ 2 = -(ρ.im : ℂ) ^ 2 := by
    have hρ : ρ = (ρ.im : ℂ) * I := by simpa [hre] using (re_add_im ρ).symm
    conv_lhs => rw [hρ]
    rw [mul_pow, I_sq, mul_neg_one]
  rw [hneg, ← mul_pow, weierstrassFactor_one_left_mul_neg]
  congr 1
  rw [mul_pow, inv_pow, ← div_eq_inv_mul, hρ_sq, div_neg, sub_neg_eq_add]

/-- With total division `z / 0 = 0`, `weierstrassFactor p (z / a)` vanishes if and only if `a ≠ 0`
and `a = z`. -/
theorem weierstrassFactor_div_eq_zero_iff (p : ℕ) (a z : ℂ) :
    weierstrassFactor p (z / a) = 0 ↔ a ≠ 0 ∧ a = z := by
  rw [weierstrassFactor_eq_zero_iff]
  by_cases ha : a = 0
  · simp [ha]
  · simp [ha, div_eq_one_iff_eq ha, eq_comm]

/-- The derivative of `E_p` is `-z ^ p * exp (-logTaylor (p + 1) (-z))`. -/
theorem hasDerivAt_weierstrassFactor (p : ℕ) (z : ℂ) :
    HasDerivAt (weierstrassFactor p)
      (-z ^ p * exp (-logTaylor (p + 1) (-z))) z := by
  have h := ((hasDerivAt_const z (1 : ℂ)).sub (hasDerivAt_id z)).mul
    ((hasDerivAt_neg_logTaylor_neg p z).cexp)
  convert h using 1
  · exact funext (weierstrassFactor_def p)
  · dsimp only [Pi.sub_apply, id_eq]
    have hg := mul_neg_geom_sum z p
    linear_combination -exp (-logTaylor (p + 1) (-z)) * hg

/-- Every primary factor is complex differentiable everywhere. -/
@[fun_prop]
theorem differentiable_weierstrassFactor (p : ℕ) :
    Differentiable ℂ (weierstrassFactor p) :=
  fun z ↦ (hasDerivAt_weierstrassFactor p z).differentiableAt

/-- Every primary factor is analytic at every complex point. -/
@[fun_prop]
theorem analyticAt_weierstrassFactor (p : ℕ) (z : ℂ) :
    AnalyticAt ℂ (weierstrassFactor p) z := by
  exact (differentiable_weierstrassFactor p).analyticAt z

/-- The derivative of a primary factor. -/
@[simp]
theorem deriv_weierstrassFactor (p : ℕ) (z : ℂ) :
    deriv (weierstrassFactor p) z = -z ^ p * exp (-logTaylor (p + 1) (-z)) :=
  (hasDerivAt_weierstrassFactor p z).deriv

/-- The unique zero of every elementary factor is simple. -/
theorem analyticOrderAt_weierstrassFactor_one (p : ℕ) :
    analyticOrderAt (weierstrassFactor p) 1 = 1 := by
  apply (analyticAt_weierstrassFactor p 1).analyticOrderAt_eq_one_of_zero_deriv_ne_zero
    (weierstrassFactor_one p)
  simp [deriv_weierstrassFactor]

/-- The rational logarithmic derivative, using total division at the unique zero. -/
theorem logDeriv_weierstrassFactor (p : ℕ) (z : ℂ) :
    logDeriv (weierstrassFactor p) z = -z ^ p / (1 - z) := by
  rw [logDeriv_apply, deriv_weierstrassFactor, weierstrassFactor_def]
  exact mul_div_mul_right _ _ (exp_ne_zero _)

/-- The radial derivative profile has total mass one on the unit interval. -/
private noncomputable abbrev primaryFactorProfile (p : ℕ) (t : ℝ) : ℝ :=
  t ^ p * Real.exp (∑ k ∈ Finset.range p, t ^ (k + 1) / (k + 1))

private theorem norm_primaryFactor_derivative_smul_le (p : ℕ) {t : ℝ} (ht : 0 ≤ t)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖-(t • z) ^ p * exp (-logTaylor (p + 1) (-(t • z)))‖ ≤
      ‖z‖ ^ p * primaryFactorProfile p t := by
  have hs : (-logTaylor (p + 1) (-(t • z))).re ≤
      ∑ k ∈ Finset.range p, t ^ (k + 1) / (k + 1) := by
    rw [neg_logTaylor_succ_neg_eq_sum, Complex.re_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    calc
      _ ≤ ‖(t • z) ^ (k + 1) / (k + 1 : ℂ)‖ := re_le_norm _
      _ = (t * ‖z‖) ^ (k + 1) / (k + 1 : ℝ) := by
        rw [norm_div, norm_pow, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht,
          ← Nat.cast_add_one, norm_natCast, Nat.cast_add_one]
      _ ≤ t ^ (k + 1) / (k + 1) := by
        gcongr
        exact mul_le_of_le_one_right ht hz
  calc
    _ ≤ ‖t • z‖ ^ p * Real.exp (∑ k ∈ Finset.range p, t ^ (k + 1) / (k + 1)) := by
      rw [norm_mul, norm_neg, norm_pow, norm_exp]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hs) (by positivity)
    _ = ‖z‖ ^ p * primaryFactorProfile p t := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht, mul_pow]
      dsimp only [primaryFactorProfile]
      ring

private theorem mul_integral_deriv_weierstrassFactor (p : ℕ) (z : ℂ) :
    z * ∫ t : ℝ in 0..1, deriv (weierstrassFactor p) (t • z) =
      weierstrassFactor p z - 1 := by
  have hcont : ContinuousOn
      (fun t : ℝ ↦ deriv (weierstrassFactor p) (0 + t • z)) (Set.Icc 0 1) := by
    simp only [deriv_weierstrassFactor]
    unfold logTaylor
    fun_prop
  simpa only [zero_add, smul_eq_mul, weierstrassFactor_zero] using
    (intervalIntegral.integral_unitInterval_deriv_eq_sub
      (f := weierstrassFactor p) (f' := deriv (weierstrassFactor p)) (z₀ := 0) (z₁ := z)
      hcont (fun t _ ↦ (differentiable_weierstrassFactor p _).hasDerivAt))

private theorem integral_primaryFactorProfile (p : ℕ) :
    ∫ t : ℝ in 0..1, primaryFactorProfile p t = 1 := by
  have hd (t : ℝ) :
      -((t : ℂ) ^ p) * exp (-logTaylor (p + 1) (-(t : ℂ))) =
        -(primaryFactorProfile p t : ℂ) := by
    rw [neg_logTaylor_succ_neg_eq_sum]
    simp only [primaryFactorProfile, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_exp, Complex.ofReal_sum, Complex.ofReal_div ]
    push_cast
    ring
  have heq := mul_integral_deriv_weierstrassFactor p 1
  simp only [one_mul, real_smul, mul_one, weierstrassFactor_one,
    zero_sub, deriv_weierstrassFactor, hd, intervalIntegral.integral_neg,
    intervalIntegral.integral_ofReal, neg_inj] at heq
  exact_mod_cast heq

/-- Every primary factor differs from one by at most its first omitted power on the entire
closed unit disk, including zero genus and the factor's simple zero at one. -/
theorem norm_weierstrassFactor_sub_one_le (p : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖weierstrassFactor p z - 1‖ ≤ ‖z‖ ^ (p + 1) := by
  have hbound : ∀ᵐ t : ℝ, t ∈ Set.Ioc 0 1 →
      ‖deriv (weierstrassFactor p) (t • z)‖ ≤ ‖z‖ ^ p * primaryFactorProfile p t := by
    filter_upwards with t ht
    rw [deriv_weierstrassFactor]
    exact norm_primaryFactor_derivative_smul_le p ht.1.le hz
  rw [← mul_integral_deriv_weierstrassFactor p z, norm_mul]
  calc
    _ ≤ ‖z‖ * ∫ t : ℝ in 0..1, ‖z‖ ^ p * primaryFactorProfile p t := by
      gcongr
      exact intervalIntegral.norm_integral_le_of_norm_le zero_le_one hbound
        ((continuous_const.mul (by unfold primaryFactorProfile; fun_prop)).intervalIntegrable 0 1)
    _ = ‖z‖ ^ (p + 1) := by
      rw [intervalIntegral.integral_const_mul, integral_primaryFactorProfile, mul_one, pow_succ']

/-- Every primary factor has a global exponential bound of order `p + 1`:
`‖E_p z‖ ≤ exp ((p + 1) * ‖z‖ ^ (p + 1))` on the whole plane, including genus zero. -/
theorem norm_weierstrassFactor_le_exp (p : ℕ) (z : ℂ) :
    ‖weierstrassFactor p z‖ ≤ Real.exp ((p + 1) * ‖z‖ ^ (p + 1)) := by
  rcases le_or_gt ‖z‖ 1 with hz | hz
  · calc
      _ ≤ ‖(1 : ℂ)‖ + ‖weierstrassFactor p z - 1‖ := norm_le_norm_add_norm_sub' _ _
      _ ≤ ‖z‖ ^ (p + 1) + 1 := by
        rw [norm_one, add_comm]
        gcongr
        exact norm_weierstrassFactor_sub_one_le p hz
      _ ≤ Real.exp (‖z‖ ^ (p + 1)) := Real.add_one_le_exp _
      _ ≤ _ := Real.exp_le_exp.mpr
        (le_mul_of_one_le_left (by positivity) (by linarith [p.cast_nonneg (α := ℝ)]))
  · -- Outside the unit disk the linear factor and each exponent term are at most `‖z‖ ^ (p + 1)`.
    have hlin : ‖1 - z‖ ≤ Real.exp (‖z‖ ^ (p + 1)) :=
      calc
        _ ≤ ‖z‖ + 1 := by simpa [add_comm] using norm_sub_le (1 : ℂ) z
        _ ≤ Real.exp ‖z‖ := Real.add_one_le_exp _
        _ ≤ _ := Real.exp_le_exp.mpr (le_self_pow₀ hz.le (by omega))
    have hexp : (∑ k ∈ Finset.range p, z ^ (k + 1) / (k + 1)).re ≤ p * ‖z‖ ^ (p + 1) :=
      calc
        _ ≤ ∑ k ∈ Finset.range p, ‖z ^ (k + 1) / (k + 1)‖ :=
          (re_le_norm _).trans (norm_sum_le _ _)
        _ ≤ ∑ _k ∈ Finset.range p, ‖z‖ ^ (p + 1) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [norm_div, norm_pow, ← Nat.cast_add_one, norm_natCast]
          calc
            _ ≤ ‖z‖ ^ (k + 1) := div_le_self (by positivity) (by simp)
            _ ≤ ‖z‖ ^ (p + 1) :=
              pow_le_pow_right₀ hz.le (by simpa using (Finset.mem_range.mp hk).le)
        _ = p * ‖z‖ ^ (p + 1) := by simp
    rw [weierstrassFactor_eq_mul_exp_sum, norm_mul, norm_exp]
    calc
      _ ≤ Real.exp (‖z‖ ^ (p + 1)) * Real.exp (p * ‖z‖ ^ (p + 1)) := by gcongr
      _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- Away from its zero, a primary factor is the exponential of the remainder of the Taylor
series of `log (1 - z)` after its first `p` terms. -/
theorem weierstrassFactor_eq_exp_log_sub_logTaylor (p : ℕ) {z : ℂ} (hz : z ≠ 1) :
    weierstrassFactor p z = exp (log (1 - z) - logTaylor (p + 1) (-z)) := by
  rw [weierstrassFactor_def, sub_eq_add_neg (log (1 - z)), exp_add,
    exp_log (sub_ne_zero.mpr hz.symm)]

/-- Away from its zero, the logarithm of the norm of a primary factor splits into the linear
factor and the real part of the exponent. -/
theorem log_norm_weierstrassFactor (p : ℕ) {z : ℂ} (hz : z ≠ 1) :
    Real.log ‖weierstrassFactor p z‖ =
      Real.log ‖1 - z‖ + (∑ k ∈ Finset.range p, z ^ (k + 1) / (k + 1)).re := by
  rw [weierstrassFactor_eq_mul_exp_sum, norm_mul, norm_exp,
    Real.log_mul (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz.symm)) (Real.exp_ne_zero _),
    Real.log_exp]

/-- A lower bound for `log ‖E_p z‖` valid on the whole plane: the linear factor contributes
`log ‖1 - z‖`, and the exponent loses at most the norms of its terms. At the zero `z = 1` both
logarithms are the junk value zero. -/
theorem neg_log_norm_weierstrassFactor_le_sum (p : ℕ) (z : ℂ) :
    -Real.log ‖weierstrassFactor p z‖ ≤
      -Real.log ‖1 - z‖ + ∑ k ∈ Finset.range p, ‖z‖ ^ (k + 1) / (k + 1) := by
  rcases eq_or_ne z 1 with rfl | hz
  · simp only [weierstrassFactor_one, norm_zero, Real.log_zero, sub_self, neg_zero, zero_add]
    positivity
  rw [log_norm_weierstrassFactor p hz, re_sum, neg_add, ← Finset.sum_neg_distrib]
  gcongr with k
  refine (neg_le_abs _).trans ((abs_re_le_norm _).trans_eq ?_)
  rw [norm_div, norm_pow, ← Nat.cast_add_one, norm_natCast, Nat.cast_add_one]

/-- The crude form of `neg_log_norm_weierstrassFactor_le_sum`: each of the `p` exponent terms
is at most `max 1 ‖z‖ ^ p` in norm. -/
theorem neg_log_norm_weierstrassFactor_le_mul_max (p : ℕ) (z : ℂ) :
    -Real.log ‖weierstrassFactor p z‖ ≤ -Real.log ‖1 - z‖ + p * max 1 ‖z‖ ^ p := by
  refine (neg_log_norm_weierstrassFactor_le_sum p z).trans (add_le_add_right ?_ _)
  calc
    _ ≤ ∑ _k ∈ Finset.range p, max 1 ‖z‖ ^ p := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      calc
        _ ≤ ‖z‖ ^ (k + 1) := div_le_self (by positivity) (by simp)
        _ ≤ max 1 ‖z‖ ^ (k + 1) := by gcongr; exact le_max_right _ _
        _ ≤ max 1 ‖z‖ ^ p := pow_le_pow_right₀ (le_max_left _ _) (Finset.mem_range.mp hk)
    _ = p * max 1 ‖z‖ ^ p := by simp

/-- On the open unit disk, `-log ‖E_p z‖` is at most the Taylor remainder bound of
`log (1 - z)` after its first `p` terms. -/
theorem neg_log_norm_weierstrassFactor_le (p : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    -Real.log ‖weierstrassFactor p z‖ ≤ ‖z‖ ^ (p + 1) * (1 - ‖z‖)⁻¹ / (p + 1) := by
  have hz1 : z ≠ 1 := by
    rintro rfl
    simp at hz
  have h := norm_log_sub_logTaylor_le p (z := -z) (by rwa [norm_neg])
  rw [norm_neg, ← sub_eq_add_neg] at h
  rw [weierstrassFactor_eq_exp_log_sub_logTaylor p hz1, norm_exp, Real.log_exp, neg_le]
  exact (neg_le_neg ((abs_re_le_norm _).trans h)).trans (neg_abs_le _)

/-- On the closed half disk, `log ‖E_p z‖` is at least `-2 * ‖z‖ ^ (p + 1)`. -/
theorem neg_log_norm_weierstrassFactor_le_two_mul (p : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    -Real.log ‖weierstrassFactor p z‖ ≤ 2 * ‖z‖ ^ (p + 1) := by
  refine (neg_log_norm_weierstrassFactor_le p (hz.trans_lt (by norm_num))).trans ?_
  have hinv : (1 - ‖z‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) two_pos]
    linarith
  calc
    _ ≤ ‖z‖ ^ (p + 1) * (1 - ‖z‖)⁻¹ :=
      div_le_self (mul_nonneg (by positivity) (inv_nonneg.mpr (by linarith))) (by simp)
    _ ≤ ‖z‖ ^ (p + 1) * 2 := by gcongr
    _ = 2 * ‖z‖ ^ (p + 1) := mul_comm _ _

/-- On the disk of radius `1 / 4`, the exponent `log (1 - z) - logTaylor (p + 1) (-z)` of a
primary factor is at most `1 / 3` in norm and at least two thirds of its leading term
`z ^ (p + 1) / (p + 1)`. -/
private theorem norm_log_sub_logTaylor_neg_mem_Icc (p : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1 / 4) :
    ‖log (1 - z) - logTaylor (p + 1) (-z)‖ ∈
      Set.Icc (2 * ‖z‖ ^ (p + 1) / (3 * (p + 1))) (1 / 3) := by
  -- Split the exponent into its leading term `c` and the Taylor remainder `r` after it.
  set r := log (1 + -z) - logTaylor (p + 1 + 1) (-z)
  set c := logTaylor (p + 1 + 1) (-z) - logTaylor (p + 1) (-z)
  have hrc : log (1 - z) - logTaylor (p + 1) (-z) = r + c := by
    simp only [r, c, ← sub_eq_add_neg]
    ring
  set P := ‖z‖ ^ (p + 1)
  have hP0 : 0 ≤ P := by positivity
  have hP : P ≤ 1 / 4 :=
    (pow_le_of_le_one (norm_nonneg _) (hz.trans (by norm_num)) (by omega)).trans hz
  have hc : ‖c‖ = P / (p + 1) := by
    simp only [c, logTaylor_succ, Pi.add_apply, add_sub_cancel_left, norm_div, norm_mul,
      norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_natCast]
    push_cast
    rfl
  have hr : ‖r‖ ≤ P / (3 * (p + 1)) := by
    have h := norm_log_sub_logTaylor_le (p + 1) (z := -z) (by rw [norm_neg]; linarith)
    rw [norm_neg] at h
    refine h.trans ?_
    have hinv : (1 - ‖z‖)⁻¹ ≤ 4 / 3 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
    have hpow : ‖z‖ ^ (p + 1 + 1) ≤ P / 4 := by
      rw [pow_succ]
      nlinarith
    have h1 : ‖z‖ ^ (p + 1 + 1) * (1 - ‖z‖)⁻¹ ≤ P / 3 :=
      calc _ ≤ P / 4 * (4 / 3) :=
            mul_le_mul hpow hinv (inv_nonneg.mpr (by linarith)) (by positivity)
        _ = P / 3 := by ring
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  rw [hrc, Set.mem_Icc]
  constructor
  · have h := norm_sub_norm_le c (-r)
    rw [sub_neg_eq_add, add_comm, norm_neg, hc] at h
    have : P / (p + 1) - P / (3 * (p + 1)) = 2 * P / (3 * (p + 1)) := by
      field_simp
      ring
    linarith
  · have h1 : P / (3 * (p + 1)) ≤ 1 / 12 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have h2 : P / (p + 1) ≤ 1 / 4 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith [norm_add_le r c]

/-- Near the origin a primary factor differs from one by at least a fixed fraction of its first
omitted power: `‖z‖ ^ (p + 1) ≤ 3 * (p + 1) * ‖E_p z - 1‖` when `‖z‖ ≤ 1 / 4`. Together with
`norm_weierstrassFactor_sub_one_le`, this pins `‖E_p z - 1‖` to the size of `‖z‖ ^ (p + 1)`. -/
theorem pow_le_mul_norm_weierstrassFactor_sub_one (p : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1 / 4) :
    ‖z‖ ^ (p + 1) ≤ 3 * (p + 1) * ‖weierstrassFactor p z - 1‖ := by
  have hz1 : z ≠ 1 := by
    rintro rfl
    norm_num at hz
  obtain ⟨hlo, hhi⟩ := norm_log_sub_logTaylor_neg_mem_Icc p hz
  rw [weierstrassFactor_eq_exp_log_sub_logTaylor p hz1]
  set y := log (1 - z) - logTaylor (p + 1) (-z)
  -- A small exponent moves the exponential away from one by about its own size.
  have hexp : ‖y‖ - ‖y‖ ^ 2 ≤ ‖exp y - 1‖ := by
    have h := norm_exp_sub_one_sub_id_le (x := y) (by linarith)
    have := norm_sub_le (exp y - 1) (exp y - 1 - y)
    rw [sub_sub_cancel] at this
    linarith
  have hy : 2 / 3 * ‖y‖ ≤ ‖exp y - 1‖ := by nlinarith [norm_nonneg y]
  rw [div_le_iff₀ (by positivity)] at hlo
  nlinarith [norm_nonneg (exp y - 1), norm_nonneg z, pow_nonneg (norm_nonneg z) (p + 1)]

/-- A linear global upper bound for the logarithm of the norm. -/
theorem log_norm_weierstrassFactor_one_le (z : ℂ) :
    Real.log ‖weierstrassFactor 1 z‖ ≤ 2 * ‖z‖ := by
  by_cases hz : z = 1
  · subst z
    simp
  have h : 0 < ‖1 - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hz))
  rw [weierstrassFactor_one_left, norm_mul, norm_exp,
    Real.log_mul (ne_of_gt h) (Real.exp_ne_zero _), Real.log_exp]
  have hn : ‖1 - z‖ ≤ 1 + ‖z‖ := by simpa using norm_sub_le (1 : ℂ) z
  have hl := Real.log_le_sub_one_of_pos h
  have hr := re_le_norm z
  linarith

/-- Composing any elementary factor with a nonzero slope preserves its simple root. -/
theorem analyticOrderAt_weierstrassFactor_mul (p : ℕ) {c z : ℂ} (h : c * z = 1) :
    analyticOrderAt (fun w ↦ weierstrassFactor p (c * w)) z = 1 := by
  have hc : c ≠ 0 := by intro hc; simp [hc] at h
  have hd : HasDerivAt (fun w ↦ c * w) c z := by
    simpa using (hasDerivAt_id z).const_mul c
  have hg : AnalyticAt ℂ (fun w ↦ c * w) z := by fun_prop
  have heq : (fun w ↦ weierstrassFactor p (c * w)) =
      weierstrassFactor p ∘ (fun w ↦ c * w) := rfl
  rw [heq, analyticOrderAt_comp_of_deriv_ne_zero hg (by rwa [hd.deriv]), h]
  exact analyticOrderAt_weierstrassFactor_one p

/-- Analytic order of `w ↦ weierstrassFactor p (c * w)` at an arbitrary point `z : ℂ`. -/
theorem analyticOrderAt_weierstrassFactor_mul_eq_ite (p : ℕ) (c z : ℂ) :
    analyticOrderAt (fun w ↦ weierstrassFactor p (c * w)) z = if c * z = 1 then 1 else 0 := by
  split_ifs with h
  · exact analyticOrderAt_weierstrassFactor_mul p h
  · have hana : AnalyticAt ℂ (fun w ↦ weierstrassFactor p (c * w)) z := by fun_prop
    exact hana.analyticOrderAt_eq_zero.mpr (mt (weierstrassFactor_eq_zero_iff p).mp h)

/-- For a nonzero root location `a`, `w ↦ weierstrassFactor p (w / a)` has analytic order `1` at `a`
and `0` everywhere else. -/
theorem analyticOrderAt_weierstrassFactor_div (p : ℕ) {a : ℂ} (ha : a ≠ 0) (z : ℂ) :
    analyticOrderAt (fun w ↦ weierstrassFactor p (w / a)) z = if z = a then 1 else 0 := by
  simpa only [div_eq_inv_mul, inv_mul_eq_one₀ ha, eq_comm] using
    analyticOrderAt_weierstrassFactor_mul_eq_ite p a⁻¹ z

/-- The rational logarithmic derivative of the genus-one factor with slope `a`,
using total division at its pole. -/
noncomputable def logDerivWeierstrassFactorOneMul (a z : ℂ) : ℂ :=
  -a ^ 2 * z / (1 - a * z)

/-- The defining rational expression for the slope-dependent logarithmic derivative. -/
theorem logDerivWeierstrassFactorOneMul_def (a z : ℂ) :
    logDerivWeierstrassFactorOneMul a z = -a ^ 2 * z / (1 - a * z) := (rfl)

/-- The slope-dependent logarithmic derivative is quadratic in the slope while `‖a * z‖ ≤ 1 / 2`
keeps its denominator away from zero. -/
theorem norm_logDerivWeierstrassFactorOneMul_le {a z : ℂ} (h : ‖a * z‖ ≤ 1 / 2) :
    ‖logDerivWeierstrassFactorOneMul a z‖ ≤ (2 * ‖z‖) * ‖a‖ ^ 2 := by
  have hden : (1 / 2 : ℝ) ≤ ‖1 - a * z‖ := by
    have ht := norm_sub_norm_le (1 : ℂ) (a * z)
    rw [norm_one] at ht
    linarith
  calc
    _ = (‖a‖ ^ 2 * ‖z‖) / ‖1 - a * z‖ := by
      rw [logDerivWeierstrassFactorOneMul_def, norm_div, norm_mul, norm_neg, norm_pow]
    _ ≤ (‖a‖ ^ 2 * ‖z‖) / (1 / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
    _ = (2 * ‖z‖) * ‖a‖ ^ 2 := by ring

/-- At an inverse slope `ρ⁻¹`, the logarithmic derivative is the paired fraction
`1 / (z - ρ) + 1 / ρ` away from the zero `ρ` of the factor. -/
theorem logDerivWeierstrassFactorOneMul_inv {ρ z : ℂ} (hρ : ρ ≠ 0) (hz : z ≠ ρ) :
    logDerivWeierstrassFactorOneMul ρ⁻¹ z = 1 / (z - ρ) + 1 / ρ := by
  have hd : 1 - ρ⁻¹ * z ≠ 0 := sub_ne_zero.mpr fun h ↦
    hz ((inv_mul_eq_one₀ hρ).mp h.symm).symm
  rw [logDerivWeierstrassFactorOneMul_def]
  field_simp [hρ, hd, sub_ne_zero.mpr hz]
  ring

/-- The paired rational logarithmic derivative of an elementary factor with a complex slope. -/
@[simp]
theorem logDeriv_weierstrassFactor_one_mul (a z : ℂ) :
    logDeriv (fun w ↦ weierstrassFactor 1 (a * w)) z = logDerivWeierstrassFactorOneMul a z := by
  rw [logDerivWeierstrassFactorOneMul_def]
  have hd : HasDerivAt (fun w : ℂ ↦ a * w) a z := by
    simpa using (hasDerivAt_id z).const_mul a
  rw [logDeriv_fun_comp (differentiable_weierstrassFactor 1 _) hd.differentiableAt,
    logDeriv_weierstrassFactor 1, hd.deriv]
  ring

/-- The global logarithmic bound in exponential form, which also covers the zero at one. -/
theorem norm_weierstrassFactor_one_le_exp (z : ℂ) :
    ‖weierstrassFactor 1 z‖ ≤ Real.exp (2 * ‖z‖) := by
  rcases (norm_nonneg (weierstrassFactor 1 z)).eq_or_lt with h | h
  · rw [← h]
    positivity
  · rw [← Real.exp_log h]
    exact Real.exp_le_exp.mpr (log_norm_weierstrassFactor_one_le z)

end Complex
