/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan Braams, Claude
-/
module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import TauCeti.RingTheory.PowerSeries.Exp.Derivative
public import TauCeti.RingTheory.PowerSeries.Pade.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Data.Nat.Choose.Vandermonde
import TauCeti.RingTheory.PowerSeries.Exp.Basic
import TauCeti.RingTheory.PowerSeries.Derivative

/-!
# The Padé approximants of the exponential

For `k m : ℕ` the `[k/m]` Padé approximant of `eᶻ` is `p_km / q_km` with

`p_km(z) = ∑_{j ≤ k} (k + m - j)! k! / ((k + m)! (k - j)! j!) zʲ` and `q_km(z) = p_mk(-z)`.

It is the unique pair with `deg p ≤ k`, `deg q ≤ m`, `q(0) = 1` such that `q(z) eᶻ - p(z)`
vanishes to order at least `k + m + 1` at `0`.

## Main definitions

* `TauCeti.padeNum k m`, `TauCeti.padeDen k m`: the polynomials `p_km` and `q_km`.
* `TauCeti.padeRadius m`: the least modulus of a zero of the diagonal denominator,
  or `∞` when there are no zeros.

## Main results

* `TauCeti.le_padeRadius_iff`, `TauCeti.lt_padeRadius_iff`: lower bounds on the pole radius
  in terms of the denominator roots.
* `TauCeti.padeRadius_pos`, `TauCeti.padeRadius_zero`: the radius is positive and is
  infinite at order zero.
* `TauCeti.natDegree_padeNum`, `TauCeti.natDegree_padeDen`: the degrees.
* `TauCeti.isBakerPade_exp_padeNum_padeDen`: `p_km / q_km` is the Baker approximant `[k/m]` of
  the formal exponential series, in the sense of `PowerSeries.IsBakerPade`.
* `Polynomial.natCast_le_analyticOrderAt_iff_X_pow_dvd`: `q(z) eᶻ - p(z)` vanishes to order at
  least `n` at `0` exactly when `Xⁿ` divides the formal power series `p - exp · q`.
* `TauCeti.le_analyticOrderAt_padeDen_mul_exp_sub_padeNum`: the order condition.
* `PowerSeries.IsBakerPade.eq_padeNum_and_eq_padeDen`, `TauCeti.eq_padeNum_of_le_analyticOrderAt`:
  uniqueness of the normalized pair.
* `TauCeti.padeDen_eq_padeNum_comp_neg_X`: `q_km(z) = p_mk(-z)`.
* `TauCeti.factorial_mul_eval_padeNum`, `TauCeti.factorial_mul_eval_padeDen`: the values of
  `p_mn` and `q_mn` scaled by `(m + n)!`, as finite sums with binomial coefficients.
* `TauCeti.analyticAt_exp_neg_mul_padeNum_div_padeDen_sub_one`,
  `TauCeti.le_analyticOrderAt_exp_neg_mul_padeNum_div_padeDen_sub_one`,
  `TauCeti.padeResidualCoeff_eq_zero`: the residual `e^{-z} r_m(z) - 1` of the diagonal
  approximant `r_m = p_mm / q_mm` vanishes to order `2m + 1` at `0`, so its Taylor coefficients
  `cᵢ` vanish for `i ≤ 2m`. These coefficients control the backward error of scaling and squaring.

## Implementation notes

The order condition reduces, with `N = k + m` and `n ≤ N`, to the binomial identity
`∑_j (-1)ʲ C(n, j) C(N - j, k) = C(N - n, m)` (`Nat.sum_range_neg_one_pow_mul_choose_mul_choose`).

Uniqueness avoids the coprimality of `p_km` and `q_km`. If `(p, q)` satisfies the degree and order
conditions, differentiating `p - q · exp` formally `k + 1` times removes `p` and leaves
`((D + 1)^(k + 1) q) · exp` (`Polynomial.expDerivFactor`), which still vanishes to order `m`;
hence `(D + 1)^(k + 1) q = a Xᵐ` for a scalar `a`. As `D + 1` is injective on polynomials, `q` is
determined by `a`, and `q(0) = 1` fixes `a`. The numerators then agree by
`PowerSeries.IsPadePair.mul_eq_mul`.

## References

* N. J. Higham, *Functions of Matrices: Theory and Computation*, SIAM, 2008, (10.23)–(10.24),
  p. 241, (4.12), p. 79, and (10.29), p. 243.
* G. A. Baker and P. Graves-Morris, *Padé Approximants*, 2nd ed., CUP, 1996, §1.2, pp. 8–10, and
  Theorem 1.4.3, p. 28.
-/

public section

noncomputable section

open Complex Polynomial
open scoped PowerSeries Topology

namespace TauCeti

/-! ### The approximants -/

/-- The numerator `p_km` of the `[k/m]` Padé approximant of the exponential. -/
def padeNum (k m : ℕ) : ℂ[X] :=
  ∑ j ∈ Finset.range (k + 1), C (((k + m - j).factorial * k.factorial : ℂ) /
    ((k + m).factorial * (k - j).factorial * j.factorial)) * X ^ j

/-- The denominator `q_km` of the `[k/m]` Padé approximant of the exponential. -/
def padeDen (k m : ℕ) : ℂ[X] :=
  ∑ j ∈ Finset.range (m + 1), C (((k + m - j).factorial * m.factorial : ℂ) /
    ((k + m).factorial * (m - j).factorial * j.factorial) * (-1) ^ j) * X ^ j

/-- The defining formula of `padeNum`. -/
theorem padeNum_def (k m : ℕ) : padeNum k m =
    ∑ j ∈ Finset.range (k + 1), C (((k + m - j).factorial * k.factorial : ℂ) /
      ((k + m).factorial * (k - j).factorial * j.factorial)) * X ^ j := (rfl)

/-- The defining formula of `padeDen`. -/
theorem padeDen_def (k m : ℕ) : padeDen k m =
    ∑ j ∈ Finset.range (m + 1), C (((k + m - j).factorial * m.factorial : ℂ) /
      ((k + m).factorial * (m - j).factorial * j.factorial) * (-1) ^ j) * X ^ j := (rfl)

/-- The coefficients of `p_km`. -/
theorem coeff_padeNum (k m j : ℕ) : (padeNum k m).coeff j =
    if j ≤ k then ((k + m - j).factorial * k.factorial : ℂ) /
      ((k + m).factorial * (k - j).factorial * j.factorial) else 0 := by
  simp only [padeNum, finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range,
    Nat.lt_succ_iff]

/-- The coefficients of `q_km`. -/
theorem coeff_padeDen (k m j : ℕ) : (padeDen k m).coeff j =
    if j ≤ m then ((k + m - j).factorial * m.factorial : ℂ) /
      ((k + m).factorial * (m - j).factorial * j.factorial) * (-1) ^ j else 0 := by
  simp only [padeDen, finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range,
    Nat.lt_succ_iff]

/-- `p_km` has degree at most `k`. -/
theorem natDegree_padeNum_le (k m : ℕ) : (padeNum k m).natDegree ≤ k :=
  natDegree_le_iff_coeff_eq_zero.2 fun j hj ↦ by
    have hjk : ¬ j ≤ k := by exact_mod_cast hj.not_ge
    simp [coeff_padeNum, hjk]

/-- `q_km` has degree at most `m`. -/
theorem natDegree_padeDen_le (k m : ℕ) : (padeDen k m).natDegree ≤ m :=
  natDegree_le_iff_coeff_eq_zero.2 fun j hj ↦ by
    have hjm : ¬ j ≤ m := by exact_mod_cast hj.not_ge
    simp [coeff_padeDen, hjm]

/-- The coefficient of `X^k` in `p_km` is `m! / (k + m)!`. -/
theorem coeff_padeNum_self (k m : ℕ) :
    (padeNum k m).coeff k = (m.factorial : ℂ) / (k + m).factorial := by
  have hk : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
  simp [coeff_padeNum, mul_div_mul_right _ _ hk]

/-- The coefficient of `X^m` in `q_km` is `(-1)^m k! / (k + m)!`. -/
theorem coeff_padeDen_self (k m : ℕ) :
    (padeDen k m).coeff m = (-1) ^ m * k.factorial / (k + m).factorial := by
  have hm : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 m.factorial_ne_zero
  simp [coeff_padeDen, mul_div_mul_right _ _ hm, div_mul_eq_mul_div,
    mul_comm (k.factorial : ℂ) ((-1) ^ m)]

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

/-- `q_km(0) = 1`. -/
@[simp]
theorem eval_zero_padeDen (k m : ℕ) : (padeDen k m).eval 0 = 1 := by
  simp [← coeff_zero_eq_eval_zero, coeff_padeDen, Nat.factorial_ne_zero]

/-- `p_km(0) = 1`. -/
@[simp]
theorem eval_zero_padeNum (k m : ℕ) : (padeNum k m).eval 0 = 1 := by
  simp [← coeff_zero_eq_eval_zero, coeff_padeNum, Nat.factorial_ne_zero]

/-- `q_km ≠ 0`. -/
theorem padeDen_ne_zero (k m : ℕ) : padeDen k m ≠ 0 := fun h ↦ by
  simpa [h] using eval_zero_padeDen k m

open scoped ENNReal NNReal

/-- Least modulus of a pole of the diagonal Padé approximant, or `∞` if none exists. -/
noncomputable def padeRadius (m : ℕ) : ℝ≥0∞ :=
  ⨅ z ∈ (padeDen m m).roots, (‖z‖₊ : ℝ≥0∞)

/-- The radius is the infimum over the roots of the denominator. -/
theorem padeRadius_def (m : ℕ) :
    padeRadius m = ⨅ z ∈ (padeDen m m).roots, (‖z‖₊ : ℝ≥0∞) := (rfl)

/-- Each zero of the diagonal Padé denominator bounds the pole radius from above. -/
theorem padeRadius_le_eNorm_of_eval_padeDen_eq_zero {m : ℕ} {z : ℂ}
    (hz : (padeDen m m).eval z = 0) : padeRadius m ≤ ‖z‖ₑ := by
  rw [padeRadius_def]
  exact iInf₂_le z ((Polynomial.mem_roots (padeDen_ne_zero m m)).mpr hz)

/-- An extended nonnegative real is a lower bound on the pole radius exactly when it
bounds the modulus of every denominator root from below. -/
theorem le_padeRadius_iff {m : ℕ} {r : ℝ≥0∞} :
    r ≤ padeRadius m ↔ ∀ z : ℂ, (padeDen m m).eval z = 0 → r ≤ ‖z‖ₑ := by
  refine ⟨fun h _ hz ↦ h.trans (padeRadius_le_eNorm_of_eval_padeDen_eq_zero hz), ?_⟩
  intro h
  rw [padeRadius_def]
  exact le_iInf₂ fun z hz ↦ h z ((Polynomial.mem_roots (padeDen_ne_zero m m)).mp hz)

/-- The order-zero denominator is constant and has no poles. -/
@[simp]
theorem padeRadius_zero : padeRadius 0 = ⊤ := by
  apply top_unique
  rw [le_padeRadius_iff]
  intro z hz
  simp [padeDen_def] at hz

/-- A finite radius lies below the first pole exactly when the closed disk of that radius
contains no denominator root. This includes the constant denominator. -/
theorem lt_padeRadius_iff {m : ℕ} {r : ℝ≥0} :
    (r : ℝ≥0∞) < padeRadius m ↔ ∀ z : ℂ, (padeDen m m).eval z = 0 → r < ‖z‖₊ := by
  classical
  rw [padeRadius_def]
  simp_rw [← Multiset.mem_toFinset]
  rw [← Finset.inf_eq_iInf, Finset.lt_inf_iff ENNReal.coe_lt_top]
  simp only [Multiset.mem_toFinset, Polynomial.mem_roots (padeDen_ne_zero m m),
    Polynomial.IsRoot.def, ENNReal.coe_lt_coe]

/-- The first pole of a diagonal Padé approximant is a positive distance from zero. -/
theorem padeRadius_pos (m : ℕ) : 0 < padeRadius m := by
  rw [← ENNReal.coe_zero, lt_padeRadius_iff]
  intro z hz
  apply nnNorm_pos.mpr
  rintro rfl
  simp at hz

/-- `q_km(z) = p_mk(-z)`. -/
theorem padeDen_eq_padeNum_comp_neg_X (k m : ℕ) : padeDen k m = (padeNum m k).comp (-X) := by
  refine Polynomial.funext fun z ↦ ?_
  simp only [padeDen, padeNum, eval_comp, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X,
    eval_neg, add_comm m k]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [neg_pow]
  ring

/-- The numerator of the `[m/n]` Padé approximant of the exponential, scaled by `(m + n)!`:
`(m + n)! p(z) = ∑_{k ≤ m} C(m, k) (m + n - k)! zᵏ`. -/
theorem factorial_mul_eval_padeNum (m n : ℕ) (z : ℂ) :
    ((m + n).factorial : ℂ) * (padeNum m n).eval z =
      ∑ k ∈ Finset.range (m + 1), (m.choose k : ℂ) * (m + n - k).factorial * z ^ k := by
  rw [padeNum_def, eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  have : ((m + n).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [Nat.cast_choose ℂ hkm]
  simp only [eval_mul, eval_C, eval_pow, eval_X]
  field_simp

/-- The denominator of the `[m/n]` Padé approximant of the exponential, scaled by `(m + n)!`:
`(m + n)! q(z) = ∑_{k ≤ n} C(n, k) (m + n - k)! (-z)ᵏ`. -/
theorem factorial_mul_eval_padeDen (m n : ℕ) (z : ℂ) :
    ((m + n).factorial : ℂ) * (padeDen m n).eval z =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * (m + n - k).factorial * (-z) ^ k := by
  rw [padeDen_eq_padeNum_comp_neg_X, eval_comp, eval_neg, eval_X, add_comm m n,
    factorial_mul_eval_padeNum]

open scoped Nat ComplexOrder in
/-- For `x ≥ 0` the denominator `q` of the `[m/n]` Padé approximant of the exponential is real
and positive at `-x`, in the order `ComplexOrder`. -/
theorem eval_padeDen_neg_ofReal_pos (m n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 < (padeDen m n).eval (-(x : ℂ)) := by
  have h := factorial_mul_eval_padeDen m n (-(x : ℂ))
  have hN : ((m + n)! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  -- the scaled value `(m + n)! q(-x) = ∑ₖ C(n, k) (m + n - k)! xᵏ` has a positive constant term
  have hS : (0 : ℝ) < ((m + n)! : ℝ)⁻¹ *
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (m + n - k)! * x ^ k := by
    rw [Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, pow_zero, mul_one, one_mul]
    positivity
  have hq : (padeDen m n).eval (-(x : ℂ)) = ((((m + n)! : ℝ)⁻¹ *
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (m + n - k)! * x ^ k : ℝ) : ℂ) := by
    rw [neg_neg] at h
    push_cast
    rw [← h, inv_mul_cancel_left₀ hN]
  rw [hq]
  exact Complex.zero_lt_real.2 hS

/-! ### The order condition, formally -/

/-- The coefficients of `q_km` through `k + m`, with binomial coefficients. -/
private theorem coeff_padeDen_eq_choose {k m j : ℕ} (hj : j ≤ k + m) :
    (padeDen k m).coeff j =
      (-1) ^ j * (k + m - j).choose k / ((k + m).choose k * j.factorial) := by
  rw [coeff_padeDen]
  split_ifs with hjm
  · have h₁ : k + m - j - k = m - j := by omega
    have h₂ : k + m - k = m := by omega
    rw [Nat.cast_choose ℂ (by omega : k ≤ k + m - j), Nat.cast_choose ℂ (by omega : k ≤ k + m),
      h₁, h₂]
    field_simp
  · rw [Nat.choose_eq_zero_of_lt (by omega : k + m - j < k)]
    simp

/-- The coefficients of `p_km` through `k + m`, with binomial coefficients. -/
private theorem coeff_padeNum_eq_choose {k m j : ℕ} (hj : j ≤ k + m) :
    (padeNum k m).coeff j = (k + m - j).choose m / ((k + m).choose k * j.factorial) := by
  rw [coeff_padeNum]
  split_ifs with hjk
  · have h₁ : k + m - j - m = k - j := by omega
    have h₂ : k + m - k = m := by omega
    rw [Nat.cast_choose ℂ (by omega : m ≤ k + m - j), Nat.cast_choose ℂ (by omega : k ≤ k + m),
      h₁, h₂]
    field_simp
  · rw [Nat.choose_eq_zero_of_lt (by omega : k + m - j < m)]
    simp

/-- **The order condition, formally**: `p_km / q_km` is the Baker approximant `[k/m]` of the
exponential series. -/
theorem isBakerPade_exp_padeNum_padeDen (k m : ℕ) :
    PowerSeries.IsBakerPade (PowerSeries.exp ℂ) k m (padeNum k m) (padeDen k m) := by
  refine PowerSeries.isBakerPade_iff.2 ⟨natDegree_padeNum_le k m, natDegree_padeDen_le k m,
    eval_zero_padeDen k m, PowerSeries.X_pow_dvd_iff.2 fun n hn ↦ ?_⟩
  have hn : n ≤ k + m := Nat.lt_succ_iff.1 hn
  rw [map_sub, Polynomial.coeff_coe, mul_comm, Polynomial.coeff_coe_mul_exp, sub_eq_zero,
    coeff_padeNum_eq_choose hn, ← Nat.sum_range_neg_one_pow_mul_choose_mul_choose hn,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have hn0 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  rw [coeff_padeDen_eq_choose (hj.trans hn), Nat.cast_choose ℂ hj]
  field_simp

/-! ### From the formal order to the analytic order -/

/-- The `i`-th derivative at `0` of `q(z) eᶻ - p(z)` is `i!` times the `i`-th coefficient of the
formal power series `q · exp - p`. -/
private theorem iteratedDeriv_eval_mul_exp_sub_eval (p q : ℂ[X]) (i : ℕ) :
    iteratedDeriv i (fun z ↦ q.eval z * exp z - p.eval z) 0 =
      i.factorial * PowerSeries.coeff i
        ((q : PowerSeries ℂ) * PowerSeries.exp ℂ - (p : PowerSeries ℂ)) := by
  have hq : ContDiffAt ℂ i (fun z ↦ q.eval z) 0 :=
    (AnalyticOnNhd.eval_polynomial q 0 trivial).contDiffAt
  have he : ContDiffAt ℂ i exp 0 := contDiff_exp.contDiffAt
  have hp : ContDiffAt ℂ i (fun z ↦ p.eval z) 0 :=
    (AnalyticOnNhd.eval_polynomial p 0 trivial).contDiffAt
  have hqe : ContDiffAt ℂ i ((fun z ↦ q.eval z) * exp) 0 := hq.mul he
  -- the Leibniz rule, with the derivatives at `0` of the polynomials read off their coefficients
  have hcalc : iteratedDeriv i (fun z ↦ q.eval z * exp z - p.eval z) 0 =
      ∑ j ∈ Finset.range (i + 1), (i.choose j : ℂ) * (j.factorial * q.coeff j) -
        i.factorial * p.coeff i := by
    -- the function is, by definition of the pointwise operations, `(eval · q) * exp - eval · p`
    rw [show (fun z ↦ q.eval z * exp z - p.eval z) = (fun z ↦ q.eval z) * exp - fun z ↦ p.eval z
      from rfl, iteratedDeriv_sub hqe hp, iteratedDeriv_mul hq he,
      Polynomial.iteratedDeriv_eval_zero]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.iteratedDeriv_eval_zero, iteratedDeriv_eq_iterate, iter_deriv_exp, exp_zero,
      mul_one]
  -- the coefficients of `q · exp - p`
  rw [hcalc, map_sub, Polynomial.coeff_coe_mul_exp, Polynomial.coeff_coe, mul_sub, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj : j ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have hj0 : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 j.factorial_ne_zero
  rw [Nat.cast_choose ℂ hj]
  field_simp

/-- The function `q(z) e^z - p(z)` is analytic at every point `z₀`. -/
theorem _root_.Polynomial.analyticAt_eval_mul_exp_sub_eval (p q : ℂ[X]) (z₀ : ℂ) :
    AnalyticAt ℂ (fun z ↦ q.eval z * exp z - p.eval z) z₀ :=
  ((AnalyticOnNhd.eval_polynomial q z₀ trivial).mul analyticAt_cexp).sub
    (AnalyticOnNhd.eval_polynomial p z₀ trivial)

/-- `q(z) eᶻ - p(z)` vanishes to order at least `n` at `0` exactly when `Xⁿ` divides the formal
power series `p - exp · q`. -/
theorem _root_.Polynomial.natCast_le_analyticOrderAt_iff_X_pow_dvd (p q : ℂ[X]) (n : ℕ) :
    (n : ℕ∞) ≤ analyticOrderAt (fun z ↦ q.eval z * exp z - p.eval z) 0 ↔
      PowerSeries.X ^ n ∣ (p : PowerSeries ℂ) - PowerSeries.exp ℂ * (q : PowerSeries ℂ) := by
  have han := p.analyticAt_eval_mul_exp_sub_eval q 0
  rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero han, ← dvd_neg, neg_sub, mul_comm,
    PowerSeries.X_pow_dvd_iff]
  simp [iteratedDeriv_eval_mul_exp_sub_eval, Nat.factorial_ne_zero]

/-- **The order condition**: `q_km(z) eᶻ - p_km(z)` vanishes to order at least `k + m + 1` at `0`.
-/
theorem le_analyticOrderAt_padeDen_mul_exp_sub_padeNum (k m : ℕ) :
    ((k + m + 1 : ℕ) : ℕ∞) ≤
      analyticOrderAt (fun z ↦ (padeDen k m).eval z * exp z - (padeNum k m).eval z) 0 :=
  (Polynomial.natCast_le_analyticOrderAt_iff_X_pow_dvd _ _ _).2
    (isBakerPade_exp_padeNum_padeDen k m).X_pow_dvd

/-! ### Uniqueness -/

/-- If `p / q` is a Baker approximant of type `(k, m)` of the exponential series, then
`(D + 1)^(k + 1) q` is a scalar multiple of `Xᵐ`, where `D` is the derivative. -/
theorem exists_expDerivFactor_eq_C_mul_X_pow_of_isBakerPade {k m : ℕ} {p q : ℂ[X]}
    (h : PowerSeries.IsBakerPade (PowerSeries.exp ℂ) k m p q) :
    ∃ a : ℂ, expDerivFactor 1 (k + 1) q = C a * X ^ m := by
  set S := expDerivFactor 1 (k + 1) q
  have hexp : d⁄dX (PowerSeries.exp ℂ) = PowerSeries.C (1 : ℂ) * PowerSeries.exp ℂ := by
    rw [PowerSeries.derivative_exp, map_one, one_mul]
  -- the `k + 1`-th derivative of `p - q · exp` still vanishes to order `m`
  have hd : PowerSeries.X ^ m ∣
      (d⁄dX)^[k + 1] ((p : PowerSeries ℂ) - (q : PowerSeries ℂ) * PowerSeries.exp ℂ) := by
    have hX : PowerSeries.X ^ (k + m + 1) ∣
        (p : PowerSeries ℂ) - (q : PowerSeries ℂ) * PowerSeries.exp ℂ := by
      rw [mul_comm]
      exact h.X_pow_dvd
    refine PowerSeries.X_pow_dvd_iff.2 fun i hi ↦ ?_
    rw [PowerSeries.coeff_iterate_derivative, PowerSeries.X_pow_dvd_iff.1 hX _ (by omega),
      mul_zero]
  -- differentiating `k + 1` times removes `p`, of degree at most `k` ...
  have hp : (d⁄dX)^[k + 1] (p : PowerSeries ℂ) = 0 := by
    rw [PowerSeries.iterate_derivative_coe, iterate_derivative_eq_zero
      (h.natDegree_num_le.trans_lt (Nat.lt_succ_self k)), Polynomial.coe_zero]
  -- ... and turns `q · exp` into `S · exp`
  have hqe : (d⁄dX)^[k + 1] ((q : PowerSeries ℂ) * PowerSeries.exp ℂ) =
      (S : PowerSeries ℂ) * PowerSeries.exp ℂ :=
    PowerSeries.iterate_derivative_coe_mul_of_derivative_eq_C_mul hexp q (k + 1)
  -- so `Xᵐ` divides `S · exp`, hence `S`, as `exp` is a unit
  rw [iterate_map_sub, hp, hqe, zero_sub, dvd_neg, (PowerSeries.isUnit_exp ℂ).dvd_mul_right] at hd
  -- `S` has degree at most `m` and its coefficients below `m` vanish
  have hS : S.natDegree ≤ m :=
    (natDegree_expDerivFactor_le 1 _ q).trans h.natDegree_den_le
  refine ⟨S.coeff m, ?_⟩
  ext i
  rw [coeff_C_mul_X_pow]
  rcases lt_trichotomy i m with hi | rfl | hi
  · simp only [hi.ne, ↓reduceIte, ← Polynomial.coeff_coe]
    exact PowerSeries.X_pow_dvd_iff.1 hd i hi
  · simp
  · simp only [hi.ne', ↓reduceIte, coeff_eq_zero_of_natDegree_lt (hS.trans_lt hi)]

/-- **Uniqueness, formally**: the only Baker approximant `[k/m]` of the exponential series is
`p_km / q_km`. -/
theorem _root_.PowerSeries.IsBakerPade.eq_padeNum_and_eq_padeDen {k m : ℕ} {p q : ℂ[X]}
    (h : PowerSeries.IsBakerPade (PowerSeries.exp ℂ) k m p q) :
    p = padeNum k m ∧ q = padeDen k m := by
  set L := expDerivFactor (1 : ℂ) (k + 1)
  have hP := isBakerPade_exp_padeNum_padeDen k m
  have hinj : Function.Injective L := expDerivFactor_injective one_ne_zero (k + 1)
  obtain ⟨a, ha⟩ := exists_expDerivFactor_eq_C_mul_X_pow_of_isBakerPade h
  obtain ⟨b, hb⟩ := exists_expDerivFactor_eq_C_mul_X_pow_of_isBakerPade hP
  -- `b q` and `a q_km` have the same image under the injective `L`
  have hq : b • q = a • padeDen k m := hinj (by
    rw [map_smul, map_smul, ha, hb, smul_eq_C_mul, smul_eq_C_mul]
    ring)
  have hab : b = a := by
    simpa [h.eval_zero] using congrArg (eval 0) hq
  subst hab
  have hb0 : b ≠ 0 := by
    rintro rfl
    have hq0 : q = 0 := hinj (by rw [ha, map_zero, zero_mul, map_zero])
    simpa [hq0] using h.eval_zero
  have hqQ : q = padeDen k m := (smul_right_inj hb0).1 hq
  refine ⟨?_, hqQ⟩
  -- the numerators agree by the cross-multiplication identity of Padé pairs
  have hx := h.isPadePair.mul_eq_mul hP.isPadePair
  rw [hqQ] at hx
  exact mul_right_cancel₀ (padeDen_ne_zero k m) hx

/-- **Uniqueness**: a pair `(p, q)` with `deg p ≤ k`, `deg q ≤ m`, `q(0) = 1` such that
`q(z) eᶻ - p(z)` vanishes to order at least `k + m + 1` at `0` is `(p_km, q_km)`. -/
theorem eq_padeNum_of_le_analyticOrderAt {k m : ℕ} {p q : ℂ[X]} (hp : p.natDegree ≤ k)
    (hq : q.natDegree ≤ m) (hq0 : q.eval 0 = 1)
    (h : ((k + m + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt (fun z ↦ q.eval z * exp z - p.eval z) 0) :
    p = padeNum k m ∧ q = padeDen k m :=
  PowerSeries.IsBakerPade.eq_padeNum_and_eq_padeDen (PowerSeries.isBakerPade_iff.2
    ⟨hp, hq, hq0, (natCast_le_analyticOrderAt_iff_X_pow_dvd p q _).1 h⟩)

/-! ### The residual of the diagonal approximant -/

/-- The Taylor coefficients `cᵢ` at `0` of the residual `e^{-z} r_m(z) - 1` of the diagonal Padé
approximant `r_m = p_mm / q_mm` of the exponential. -/
def padeResidualCoeff (m i : ℕ) : ℂ :=
  iteratedDeriv i (fun z ↦ exp (-z) * ((padeNum m m).eval z / (padeDen m m).eval z) - 1) 0 /
    (i.factorial : ℂ)

/-- The defining formula of `padeResidualCoeff`. -/
theorem padeResidualCoeff_def (m i : ℕ) : padeResidualCoeff m i =
    iteratedDeriv i (fun z ↦ exp (-z) * ((padeNum m m).eval z / (padeDen m m).eval z) - 1) 0 /
      (i.factorial : ℂ) := (rfl)

/-- The residual `e^{-z} r_m(z) - 1` of the diagonal approximant is analytic at `0`. -/
theorem analyticAt_exp_neg_mul_padeNum_div_padeDen_sub_one (m : ℕ) :
    AnalyticAt ℂ (fun z ↦ exp (-z) * ((padeNum m m).eval z / (padeDen m m).eval z) - 1) 0 :=
  ((analyticAt_cexp.comp analyticAt_id.neg).mul
    ((AnalyticOnNhd.eval_polynomial _ 0 trivial).div (AnalyticOnNhd.eval_polynomial _ 0 trivial)
      (by simp))).sub analyticAt_const

/-- The residual `e^{-z} r_m(z) - 1` of the diagonal approximant vanishes to order at least
`2m + 1` at `0`. -/
theorem le_analyticOrderAt_exp_neg_mul_padeNum_div_padeDen_sub_one (m : ℕ) :
    ((2 * m + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt
      (fun z ↦ exp (-z) * ((padeNum m m).eval z / (padeDen m m).eval z) - 1) 0 := by
  have hp : AnalyticAt ℂ (fun z ↦ (padeNum m m).eval z) 0 :=
    AnalyticOnNhd.eval_polynomial _ 0 trivial
  have hq : AnalyticAt ℂ (fun z ↦ (padeDen m m).eval z) 0 :=
    AnalyticOnNhd.eval_polynomial _ 0 trivial
  have hq0 : (padeDen m m).eval 0 ≠ 0 := by simp
  have he : AnalyticAt ℂ (fun z : ℂ ↦ exp (-z)) 0 := analyticAt_cexp.comp analyticAt_id.neg
  have hg := le_analyticOrderAt_padeDen_mul_exp_sub_padeNum m m
  rw [show m + m + 1 = 2 * m + 1 by ring] at hg
  -- near `0`, the residual is `-(e^{-z} / q_mm(z)) (q_mm(z) eᶻ - p_mm(z))`
  have hev : (fun z ↦ exp (-z) * ((padeNum m m).eval z / (padeDen m m).eval z) - 1) =ᶠ[𝓝 0]
      fun z ↦ -(exp (-z) / (padeDen m m).eval z) *
        ((padeDen m m).eval z * exp z - (padeNum m m).eval z) := by
    filter_upwards [hq.continuousAt.eventually_ne hq0] with z hz
    have hexp : exp (-z) * exp z = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
    field_simp
    linear_combination (padeDen m m).eval z * hexp
  rw [analyticOrderAt_congr hev, analyticOrderAt_fun_mul
    (f := fun z ↦ -(exp (-z) / (padeDen m m).eval z))
    (g := fun z ↦ (padeDen m m).eval z * exp z - (padeNum m m).eval z)
    (he.div hq hq0).neg ((hq.mul analyticAt_cexp).sub hp)]
  exact hg.trans le_add_self

/-- **The residual coefficients vanish to order `2m`**: `cᵢ = 0` for `i ≤ 2m`. -/
theorem padeResidualCoeff_eq_zero {m i : ℕ} (hi : i ≤ 2 * m) : padeResidualCoeff m i = 0 := by
  rw [padeResidualCoeff_def, (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero
    (analyticAt_exp_neg_mul_padeNum_div_padeDen_sub_one m)).1
    (le_analyticOrderAt_exp_neg_mul_padeNum_div_padeDen_sub_one m) i (by omega), zero_div]

end TauCeti
