/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Finance.BinomialTree.RiskNeutralProb
public import TauCeti.Probability.Finance.DiscreteTime.CoxRossRubinstein

/-!
# Log-return and European prices of the refined Cox–Ross–Rubinstein tree

For an interest rate `r`, volatility `σ`, horizon `T`, and `N` periods, the refined
Cox–Ross–Rubinstein tree over `[0, T]` has per-period gross moves `u = exp (σ √(T / N))` and
`d = 1 / u`, per-period bank factor `B = exp (r T / N)`, discounted returns
`a = crrDownReturn r σ T N` and `b = crrUpReturn r σ T N`, and risk-neutral weight
`q = crrRiskNeutralProb r σ T N`.

This file defines the terminal log-return `crrLogReturn r σ T N ω` and the time-zero European
tree price `crrEuropeanPrice h s r σ T N` of a payoff `h` of the undiscounted terminal spot `S_N`,
using the price process `crrPrice` and path measure `crrMeasure` from
`TauCeti.Probability.Finance.DiscreteTime.CoxRossRubinstein`. It establishes:

- the exact scaling `crrPrice N s a b t ω i = s * crrPrice N 1 a b t ω i` and the exact path
  formulas `exp (r * T) * crrPrice N 1 a b N ω 0 = exp (σ h (2 k - N))` and
  `crrLogReturn r σ T N ω = σ h (2 k - N)` for `N ≠ 0`, where `h = √(T / N)` and `k` is the
  number of up moves along `ω`;
- the product-measure representation of `crrMeasure N p` for `0 ≤ p ≤ 1`, under which the
  log-return has mean `N (σ h) (2 p - 1)` (for `N ≠ 0`) and variance
  `N (σ h)² · 4 p (1 - p)` (for all `N`, simplifying to `σ² T · 4 p (1 - p)` when `N ≠ 0` and
  `0 ≤ T`);
- the exact no-arbitrage characterization `q ∈ (0, 1) ↔ r² T < σ² N` (for `0 < T`) and
  `q ∈ [0, 1] ↔ r² T ≤ σ² N` (for `σ ≠ 0` and `N ≠ 0`);
- the discounted expectation `∫ crrPrice N s a b t ω i ∂crrMeasure N p = s (p (1 + b) +
  (1 - p) (1 + a)) ^ (min t N)`, yielding mean `s` under the risk-neutral measure and put–call
  parity `C - P = s - K exp (-r T)` in the tree.

## Main definitions

* `TauCeti.Finance.crrLogReturn`: the terminal log-return
  `log (exp (r T) * crrPrice N 1 a b N ω 0)`.
* `TauCeti.Finance.crrEuropeanPrice`: the discounted risk-neutral expectation of `h (S_N)`.

## Main results

* `TauCeti.Finance.crrPrice_eq_mul_one`: linearity of `crrPrice` in the initial spot.
* `TauCeti.Finance.exp_mul_crrPrice_one_eq_exp_mul_sub`,
  `TauCeti.Finance.crrLogReturn_eq_sum`, `TauCeti.Finance.crrLogReturn_eq_mul_sub`: exact path
  formulas for the undiscounted terminal price and log-return.
* `TauCeti.Finance.crrMeasure_eq_pi`, `TauCeti.Finance.iIndepFun_eval_crrMeasure`: for
  `0 ≤ p ≤ 1`, `crrMeasure N p` is the product of two-point coordinate laws and the moves are
  mutually independent.
* `TauCeti.Finance.integral_crrLogReturn`, `TauCeti.Finance.variance_crrLogReturn`,
  `TauCeti.Finance.variance_crrLogReturn_of_nonneg`: exact mean and variance of `crrLogReturn`.
* `TauCeti.Finance.crrRiskNeutralProb_mem_Ioo_iff`,
  `TauCeti.Finance.crrRiskNeutralProb_mem_Icc_iff`: threshold `r² T < σ² N` (`≤`) for `q ∈ (0, 1)`
  (`q ∈ [0, 1]`).
* `TauCeti.Finance.integral_crrPrice`, `TauCeti.Finance.integral_crrPrice_crrRiskNeutralProb`,
  `TauCeti.Finance.crrEuropeanPrice_id`, `TauCeti.Finance.crrEuropeanPrice_call_sub_put`:
  expectation of the discounted price and put–call parity in the tree.

## References

* J. C. Cox, S. A. Ross and M. Rubinstein, Option pricing: a simplified approach, *Journal of
  Financial Economics* 7 (1979), no. 3, 229–263.
* N. H. Bingham, *M345F22 Mathematical Finance*, lecture notes, Imperial College London, 2016,
  Lectures 17–18.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset

namespace TauCeti.Finance

/-! ### Definitions and basic identities -/

/-- The terminal log-return `log (S_N / S_0)` of the undiscounted price over `[0, T]` in the
refined Cox–Ross–Rubinstein tree with `N` periods, started at spot `1` and compounded by the bank
account `exp (r * T)`. -/
def crrLogReturn (r σ T : ℝ) (N : ℕ) (ω : Fin N → Bool) : ℝ :=
  Real.log (Real.exp (r * T) *
    crrPrice N 1 (crrDownReturn r σ T N) (crrUpReturn r σ T N) N ω 0)

/-- Unfolds `crrLogReturn`. -/
theorem crrLogReturn_def (r σ T : ℝ) (N : ℕ) (ω : Fin N → Bool) :
    crrLogReturn r σ T N ω = Real.log (Real.exp (r * T) *
      crrPrice N 1 (crrDownReturn r σ T N) (crrUpReturn r σ T N) N ω 0) :=
  (rfl)

/-- The time-zero tree price of the European claim paying `h (S_N)` at horizon `T` from initial
spot `s`: the discounted expectation `exp (-r * T) * ∫ h (S_N) ∂(crrMeasure N q)` under the path
measure with the risk-neutral weight `q = crrRiskNeutralProb r σ T N`. -/
def crrEuropeanPrice (h : ℝ → ℝ) (s r σ T : ℝ) (N : ℕ) : ℝ :=
  Real.exp (-r * T) * ∫ ω, h (Real.exp (r * T) *
    crrPrice N s (crrDownReturn r σ T N) (crrUpReturn r σ T N) N ω 0)
      ∂crrMeasure N (crrRiskNeutralProb r σ T N)

/-- Unfolds `crrEuropeanPrice`. -/
theorem crrEuropeanPrice_def (h : ℝ → ℝ) (s r σ T : ℝ) (N : ℕ) :
    crrEuropeanPrice h s r σ T N = Real.exp (-r * T) * ∫ ω, h (Real.exp (r * T) *
      crrPrice N s (crrDownReturn r σ T N) (crrUpReturn r σ T N) N ω 0)
        ∂crrMeasure N (crrRiskNeutralProb r σ T N) :=
  (rfl)

/-- The discounted tree price is linear in the initial spot `s`. -/
theorem crrPrice_eq_mul_one (N : ℕ) (s a b : ℝ) (t : ℕ) (ω : Fin N → Bool) (i : Fin 1) :
    crrPrice N s a b t ω i = s * crrPrice N 1 a b t ω i := by
  simp [crrPrice_def]

/-- In the refined tree started at spot `1`, every gross step factor is exponential and hence the
discounted price is strictly positive at every date. -/
theorem crrPrice_one_pos (r σ T : ℝ) (N t : ℕ) (ω : Fin N → Bool) (i : Fin 1) :
    0 < crrPrice N 1 (crrDownReturn r σ T N) (crrUpReturn r σ T N) t ω i := by
  rw [crrPrice_def, one_mul]
  refine prod_pos fun k _ ↦ ?_
  rw [crrUpReturn_def, crrDownReturn_def]
  split_ifs <;> simp [Real.exp_pos]

/-- The undiscounted terminal spot from initial spot `s` equals `s * exp (crrLogReturn ...)`,
including at `N = 0`. -/
theorem exp_mul_crrPrice_eq_mul_exp_crrLogReturn (s r σ T : ℝ) (N : ℕ) (ω : Fin N → Bool) :
    Real.exp (r * T) * crrPrice N s (crrDownReturn r σ T N) (crrUpReturn r σ T N) N ω 0 =
      s * Real.exp (crrLogReturn r σ T N ω) := by
  have hpos : 0 < Real.exp (r * T) *
      crrPrice N 1 (crrDownReturn r σ T N) (crrUpReturn r σ T N) N ω 0 :=
    mul_pos (Real.exp_pos _) (crrPrice_one_pos r σ T N N ω 0)
  rw [crrPrice_eq_mul_one, crrLogReturn_def, Real.exp_log hpos]
  ring

/-- For every nonzero initial spot `s`, `crrLogReturn` equals `log (S_N / s)`. -/
theorem crrLogReturn_eq_log_div {s : ℝ} (hs : s ≠ 0) (r σ T : ℝ) (N : ℕ) (ω : Fin N → Bool) :
    crrLogReturn r σ T N ω = Real.log (Real.exp (r * T) *
      crrPrice N s (crrDownReturn r σ T N) (crrUpReturn r σ T N) N ω 0 / s) := by
  rw [crrPrice_eq_mul_one, crrLogReturn_def, ← mul_assoc, mul_comm (Real.exp (r * T)) s,
    mul_assoc, mul_div_cancel_left₀ _ hs]

/-- Rewrites `crrEuropeanPrice` in terms of `s * exp (crrLogReturn r σ T N ω)`. -/
theorem crrEuropeanPrice_eq_integral_exp_crrLogReturn (h : ℝ → ℝ) (s r σ T : ℝ) (N : ℕ) :
    crrEuropeanPrice h s r σ T N = Real.exp (-r * T) *
      ∫ ω, h (s * Real.exp (crrLogReturn r σ T N ω))
        ∂crrMeasure N (crrRiskNeutralProb r σ T N) := by
  simp_rw [crrEuropeanPrice_def, exp_mul_crrPrice_eq_mul_exp_crrLogReturn]

/-- With zero periods the discounted price is `1`, so `crrLogReturn` equals `r * T`. -/
@[simp]
theorem crrLogReturn_zero (r σ T : ℝ) (ω : Fin 0 → Bool) :
    crrLogReturn r σ T 0 ω = r * T := by
  simp [crrLogReturn_def]

/-- At zero horizon the tree is constant and the log-return vanishes for every `N`. -/
@[simp]
theorem crrLogReturn_time_zero (r σ : ℝ) (N : ℕ) (ω : Fin N → Bool) :
    crrLogReturn r σ 0 N ω = 0 := by
  simp [crrLogReturn_def, crrPrice_def, crrDownReturn_def, crrUpReturn_def]

/-- At zero horizon the tree price of any payoff `h` from spot `s` is `h s`. -/
@[simp]
theorem crrEuropeanPrice_time_zero (h : ℝ → ℝ) (s r σ : ℝ) (N : ℕ) :
    crrEuropeanPrice h s r σ 0 N = h s := by
  have hq : crrRiskNeutralProb r σ 0 N = 0 := by
    simp [crrRiskNeutralProb_def, crrDownReturn_def, crrUpReturn_def]
  have := isProbabilityMeasure_crrMeasure (T := N) (q := 0) le_rfl zero_le_one
  simp [crrEuropeanPrice_eq_integral_exp_crrLogReturn, hq]

/-! ### Exact path formulas -/

private lemma sum_ite_neg_eq_mul_sub {N : ℕ} (x : ℝ) (ω : Fin N → Bool) :
    (∑ k : Fin N, if ω k then x else -x) =
      x * (2 * ((univ.filter fun k : Fin N ↦ ω k = true).card : ℝ) - N) := by
  rw [sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have hcard := sum_filter_add_sum_filter_not (s := (univ : Finset (Fin N)))
    (p := fun k : Fin N ↦ ω k = true) (f := fun _ ↦ (1 : ℝ))
  simp only [sum_const, nsmul_eq_mul, mul_one, card_univ, Fintype.card_fin] at hcard
  linear_combination -x * hcard

/-- For `N ≠ 0`, the undiscounted terminal price from spot `1` is the exponential of the sum of
per-period log-steps `± σ √(T / N)`. -/
theorem exp_mul_crrPrice_one_eq_exp_sum {N : ℕ} (hN : N ≠ 0) (r σ T : ℝ) (ω : Fin N → Bool) :
    Real.exp (r * T) * crrPrice N 1 (crrDownReturn r σ T N) (crrUpReturn r σ T N) N ω 0 =
      Real.exp (∑ k : Fin N,
        if ω k then σ * Real.sqrt (T / N) else -(σ * Real.sqrt (T / N))) := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [crrPrice_of_le _ _ _ le_rfl, one_mul]
  have hstep : ∀ k : Fin N,
      (if ω k then 1 + crrUpReturn r σ T N else 1 + crrDownReturn r σ T N) =
        Real.exp ((if ω k then σ * Real.sqrt (T / N) else -(σ * Real.sqrt (T / N))) -
          r * T / N) := fun k ↦ by
    rw [crrUpReturn_def, crrDownReturn_def]
    split_ifs <;> ring_nf
  simp_rw [hstep]
  rw [← Real.exp_sum, ← Real.exp_add, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_div_cancel₀ _ hN', add_sub_cancel]

/-- For `N ≠ 0`, the undiscounted terminal price from spot `1` along a path with `k` up moves is
`exp (σ √(T / N) (2 k - N))`. -/
theorem exp_mul_crrPrice_one_eq_exp_mul_sub {N : ℕ} (hN : N ≠ 0) (r σ T : ℝ) (ω : Fin N → Bool) :
    Real.exp (r * T) * crrPrice N 1 (crrDownReturn r σ T N) (crrUpReturn r σ T N) N ω 0 =
      Real.exp (σ * Real.sqrt (T / N) *
        (2 * ((univ.filter fun k : Fin N ↦ ω k = true).card : ℝ) - N)) := by
  rw [exp_mul_crrPrice_one_eq_exp_sum hN, sum_ite_neg_eq_mul_sub]

/-- For `N ≠ 0`, the log-return is the sum of the `N` per-period steps `± σ √(T / N)`. -/
theorem crrLogReturn_eq_sum {N : ℕ} (hN : N ≠ 0) (r σ T : ℝ) (ω : Fin N → Bool) :
    crrLogReturn r σ T N ω =
      ∑ k : Fin N, if ω k then σ * Real.sqrt (T / N) else -(σ * Real.sqrt (T / N)) := by
  rw [crrLogReturn_def, exp_mul_crrPrice_one_eq_exp_sum hN, Real.log_exp]

/-- For `N ≠ 0`, the log-return along a path with `k` up moves is `σ √(T / N) (2 k - N)`. -/
theorem crrLogReturn_eq_mul_sub {N : ℕ} (hN : N ≠ 0) (r σ T : ℝ) (ω : Fin N → Bool) :
    crrLogReturn r σ T N ω =
      σ * Real.sqrt (T / N) *
        (2 * ((univ.filter fun k : Fin N ↦ ω k = true).card : ℝ) - N) := by
  rw [crrLogReturn_eq_sum hN, sum_ite_neg_eq_mul_sub]

/-! ### Product measure, mean, and variance of the log-return -/

/-- `crrMeasure N p` is a finite measure for every `N` and every real `p`. -/
theorem isFiniteMeasure_crrMeasure (N : ℕ) (p : ℝ) : IsFiniteMeasure (crrMeasure N p) := by
  refine ⟨?_⟩
  simp [crrMeasure_def, ENNReal.sum_lt_top]

/-- For `0 ≤ p ≤ 1`, integration against `crrMeasure N p` is the path sum weighted by
`∏ k, (if ω k then p else 1 - p)`. -/
theorem integral_crrMeasure {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (N : ℕ)
    (f : (Fin N → Bool) → ℝ) :
    ∫ ω, f ω ∂crrMeasure N p =
      ∑ ω : Fin N → Bool, (∏ k, if ω k then p else 1 - p) * f ω := by
  have := isFiniteMeasure_crrMeasure N p
  rw [integral_fintype Integrable.of_finite]
  refine sum_congr rfl fun ω _ ↦ ?_
  rw [Measure.real_def, crrMeasure_singleton,
    ENNReal.toReal_ofReal (prod_nonneg fun k _ ↦ by split_ifs <;> linarith), smul_eq_mul]

private lemma isProbabilityMeasure_twoPoint {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    IsProbabilityMeasure
      (ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false) := by
  refine ⟨?_⟩
  simp [← ENNReal.ofReal_add hp₀ (sub_nonneg.mpr hp₁)]

/-- For `0 ≤ p ≤ 1`, `crrMeasure N p` is the product of the two-point coordinate law giving `true`
mass `p` and `false` mass `1 - p`. -/
theorem crrMeasure_eq_pi {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (N : ℕ) :
    crrMeasure N p = Measure.pi fun (_ : Fin N) ↦
      ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false := by
  have := isProbabilityMeasure_twoPoint hp₀ hp₁
  rw [Measure.ext_iff_singleton]
  intro ω
  rw [crrMeasure_singleton, Measure.pi_singleton,
    ENNReal.ofReal_prod_of_nonneg fun k _ ↦ by split_ifs <;> linarith]
  refine prod_congr rfl fun k _ ↦ ?_
  cases ω k <;> simp

/-- For `0 ≤ p ≤ 1`, the coordinate moves `ω ↦ ω k` are mutually independent under
`crrMeasure N p`. -/
theorem iIndepFun_eval_crrMeasure {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (N : ℕ) :
    iIndepFun (fun (k : Fin N) (ω : Fin N → Bool) ↦ ω k) (crrMeasure N p) := by
  have := isProbabilityMeasure_twoPoint hp₀ hp₁
  rw [crrMeasure_eq_pi hp₀ hp₁]
  exact iIndepFun_pi (X := fun (_ : Fin N) (b : Bool) ↦ b) fun _ ↦ measurable_id.aemeasurable

private lemma integral_twoPoint_symm {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (x : ℝ) :
    ∫ b : Bool, (if b then x else -x) ∂(ENNReal.ofReal p • Measure.dirac true +
      ENNReal.ofReal (1 - p) • Measure.dirac false) = x * (2 * p - 1) := by
  have := isProbabilityMeasure_twoPoint hp₀ hp₁
  rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
  simp [Measure.real_def, ENNReal.toReal_ofReal hp₀, ENNReal.toReal_ofReal (sub_nonneg.mpr hp₁)]
  ring

private lemma variance_twoPoint_symm {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (x : ℝ) :
    variance (fun b : Bool ↦ if b then x else -x)
      (ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false) =
      x ^ 2 * (4 * p * (1 - p)) := by
  have := isProbabilityMeasure_twoPoint hp₀ hp₁
  rw [variance_eq_sub .of_discrete]
  have hsq : (fun b : Bool ↦ (if b then x else -x) ^ 2) = fun _ ↦ x ^ 2 := by
    ext b; cases b <;> simp
  change ∫ b : Bool, (if b then x else -x) ^ 2 ∂_ -
    (∫ b : Bool, (if b then x else -x) ∂_) ^ 2 = _
  rw [hsq, integral_const, integral_twoPoint_symm hp₀ hp₁]
  simp only [probReal_univ, one_smul]
  ring

/-- For `N ≠ 0` and `0 ≤ p ≤ 1`, the mean of `crrLogReturn` under `crrMeasure N p` is
`N * (σ * √(T / N)) * (2 * p - 1)`. -/
theorem integral_crrLogReturn {N : ℕ} (hN : N ≠ 0) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (r σ T : ℝ) :
    ∫ ω, crrLogReturn r σ T N ω ∂crrMeasure N p =
      N * (σ * Real.sqrt (T / N)) * (2 * p - 1) := by
  have := isProbabilityMeasure_twoPoint hp₀ hp₁
  simp_rw [crrLogReturn_eq_sum hN, crrMeasure_eq_pi hp₀ hp₁]
  rw [integral_finsetSum _ fun _ _ ↦ .of_finite]
  have hcoord : ∀ k : Fin N,
      ∫ ω, (if ω k then σ * Real.sqrt (T / N) else -(σ * Real.sqrt (T / N)))
        ∂Measure.pi (fun _ : Fin N ↦
          ENNReal.ofReal p • Measure.dirac true +
            ENNReal.ofReal (1 - p) • Measure.dirac false) =
        σ * Real.sqrt (T / N) * (2 * p - 1) := fun k ↦ by
    have hmp := measurePreserving_eval
      (fun _ : Fin N ↦
        ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false) k
    calc ∫ ω, (if ω k then σ * Real.sqrt (T / N) else -(σ * Real.sqrt (T / N)))
          ∂Measure.pi (fun _ : Fin N ↦
            ENNReal.ofReal p • Measure.dirac true +
              ENNReal.ofReal (1 - p) • Measure.dirac false)
        = ∫ b : Bool, (if b then σ * Real.sqrt (T / N) else -(σ * Real.sqrt (T / N)))
            ∂Measure.map (Function.eval k) (Measure.pi fun _ : Fin N ↦
              ENNReal.ofReal p • Measure.dirac true +
                ENNReal.ofReal (1 - p) • Measure.dirac false) :=
          (integral_map (φ := fun ω : Fin N → Bool ↦ ω k)
            (f := fun b : Bool ↦ if b then σ * Real.sqrt (T / N) else -(σ * Real.sqrt (T / N)))
            Measurable.of_discrete.aemeasurable .of_discrete).symm
      _ = ∫ b : Bool, (if b then σ * Real.sqrt (T / N) else -(σ * Real.sqrt (T / N)))
            ∂(ENNReal.ofReal p • Measure.dirac true +
              ENNReal.ofReal (1 - p) • Measure.dirac false) := by rw [hmp.map_eq]
      _ = σ * Real.sqrt (T / N) * (2 * p - 1) := integral_twoPoint_symm hp₀ hp₁ _
  simp_rw [hcoord, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

/-- For `0 ≤ p ≤ 1`, the variance of `crrLogReturn` under `crrMeasure N p` is
`N * (σ * √(T / N)) ^ 2 * (4 * p * (1 - p))`, for every `N : ℕ` (including `N = 0`). -/
theorem variance_crrLogReturn {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (r σ T : ℝ) (N : ℕ) :
    variance (crrLogReturn r σ T N) (crrMeasure N p) =
      N * (σ * Real.sqrt (T / N)) ^ 2 * (4 * p * (1 - p)) := by
  rcases eq_or_ne N 0 with rfl | hN
  · have hconst : crrLogReturn r σ T 0 = fun _ ↦ r * T := funext fun ω ↦ crrLogReturn_zero r σ T ω
    have := isProbabilityMeasure_crrMeasure (T := 0) hp₀ hp₁
    rw [hconst]
    simp [variance_eq_integral aemeasurable_const]
  · have := isProbabilityMeasure_twoPoint hp₀ hp₁
    have hfun : crrLogReturn r σ T N = ∑ k : Fin N, fun ω : Fin N → Bool ↦
        if ω k then σ * Real.sqrt (T / N) else -(σ * Real.sqrt (T / N)) := by
      ext ω
      simp [crrLogReturn_eq_sum hN]
    rw [hfun, crrMeasure_eq_pi hp₀ hp₁,
      variance_sum_pi (X := fun (_ : Fin N) (b : Bool) ↦
        if b then σ * Real.sqrt (T / N) else -(σ * Real.sqrt (T / N))) (fun _ ↦ .of_discrete)]
    simp_rw [variance_twoPoint_symm hp₀ hp₁, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_assoc]

/-- For `N ≠ 0` and `0 ≤ T`, `N * (σ * √(T / N)) ^ 2 = σ ^ 2 * T`. -/
theorem mul_sq_mul_sqrt_div_eq {N : ℕ} (hN : N ≠ 0) (σ : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    (N : ℝ) * (σ * Real.sqrt (T / N)) ^ 2 = σ ^ 2 * T := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [mul_pow, Real.sq_sqrt (div_nonneg hT (Nat.cast_nonneg N))]
  field_simp

/-- For `N ≠ 0`, `0 ≤ T`, and `0 ≤ p ≤ 1`, the variance of `crrLogReturn` under `crrMeasure N p`
is `σ ^ 2 * T * (4 * p * (1 - p))`. -/
theorem variance_crrLogReturn_of_nonneg {N : ℕ} (hN : N ≠ 0) {T : ℝ} (hT : 0 ≤ T) {p : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (r σ : ℝ) :
    variance (crrLogReturn r σ T N) (crrMeasure N p) = σ ^ 2 * T * (4 * p * (1 - p)) := by
  rw [variance_crrLogReturn hp₀ hp₁, mul_sq_mul_sqrt_div_eq hN σ hT]

/-! ### No-arbitrage range of `q`, discounted price expectation, and put–call parity -/

/-- The up and down returns are distinct if and only if `σ * √(T / N) ≠ 0`. -/
theorem crrUpReturn_ne_crrDownReturn_iff {r σ T : ℝ} {N : ℕ} :
    crrUpReturn r σ T N ≠ crrDownReturn r σ T N ↔ σ * Real.sqrt (T / N) ≠ 0 := by
  rw [crrUpReturn_def, crrDownReturn_def, ne_eq, sub_left_inj, Real.exp_eq_exp, sub_left_inj,
    CharZero.eq_neg_self_iff]

private lemma crrRiskNeutralProb_mem_Ioo_aux {x c : ℝ} (hx : x ≠ 0) :
    (Real.exp c - Real.exp (-x)) / (Real.exp x - Real.exp (-x)) ∈ Set.Ioo 0 1 ↔
      |c| < |x| := by
  rcases hx.lt_or_gt with hxneg | hxpos
  · have hden : 0 < -(Real.exp x - Real.exp (-x)) :=
      neg_pos.mpr (sub_neg.mpr (Real.exp_lt_exp.mpr (by linarith)))
    rw [← neg_div_neg_eq, Set.mem_Ioo, div_pos_iff_of_pos_right hden, div_lt_one hden]
    simp only [neg_sub, sub_pos, Real.exp_lt_exp, sub_lt_sub_iff_left, abs_lt, abs_of_neg hxneg,
      neg_neg]
    exact and_comm
  · have hden : 0 < Real.exp x - Real.exp (-x) := sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))
    rw [Set.mem_Ioo, div_pos_iff_of_pos_right hden, div_lt_one hden, sub_pos,
      Real.exp_lt_exp, sub_lt_sub_iff_right, Real.exp_lt_exp, abs_lt, abs_of_pos hxpos]

private lemma crrRiskNeutralProb_mem_Icc_aux {x c : ℝ} (hx : x ≠ 0) :
    (Real.exp c - Real.exp (-x)) / (Real.exp x - Real.exp (-x)) ∈ Set.Icc 0 1 ↔
      |c| ≤ |x| := by
  rcases hx.lt_or_gt with hxneg | hxpos
  · have hden : 0 < -(Real.exp x - Real.exp (-x)) :=
      neg_pos.mpr (sub_neg.mpr (Real.exp_lt_exp.mpr (by linarith)))
    rw [← neg_div_neg_eq, Set.mem_Icc, le_div_iff₀ hden, zero_mul, div_le_one hden]
    simp only [neg_sub, sub_nonneg, Real.exp_le_exp, sub_le_sub_iff_left, abs_le, abs_of_neg hxneg,
      neg_neg]
    exact and_comm
  · have hden : 0 < Real.exp x - Real.exp (-x) := sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))
    rw [Set.mem_Icc, le_div_iff₀ hden, zero_mul, div_le_one hden, sub_nonneg,
      Real.exp_le_exp, sub_le_sub_iff_right, Real.exp_le_exp, abs_le, abs_of_pos hxpos]

/-- For `0 < T`, the risk-neutral weight lies in `(0, 1)` (the no-arbitrage regime) if and only
if `r ^ 2 * T < σ ^ 2 * N`. -/
theorem crrRiskNeutralProb_mem_Ioo_iff {r σ T : ℝ} {N : ℕ} (hT : 0 < T) :
    crrRiskNeutralProb r σ T N ∈ Set.Ioo 0 1 ↔ r ^ 2 * T < σ ^ 2 * N := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp [not_lt_of_ge (mul_nonneg (sq_nonneg r) hT.le)]
  rcases eq_or_ne σ 0 with rfl | hσ
  · have hq : crrRiskNeutralProb r 0 T N = 0 := by
      simp [crrRiskNeutralProb_def, crrDownReturn_def, crrUpReturn_def]
    simp [hq, not_lt_of_ge (mul_nonneg (sq_nonneg r) hT.le)]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  have hTN : 0 < T / N := div_pos hT hNpos
  have hx : σ * Real.sqrt (T / N) ≠ 0 := mul_ne_zero hσ (Real.sqrt_pos.mpr hTN).ne'
  rw [crrRiskNeutralProb_eq, crrRiskNeutralProb_mem_Ioo_aux hx, ← sq_lt_sq, mul_pow,
    Real.sq_sqrt hTN.le, mul_div_assoc, mul_pow, pow_two (T / N), ← mul_assoc,
    mul_lt_mul_iff_left₀ hTN, ← mul_div_assoc, div_lt_iff₀ hNpos]

/-- For `σ ≠ 0` and `N ≠ 0`, the risk-neutral weight lies in `[0, 1]` if and only if
`r ^ 2 * T ≤ σ ^ 2 * N`. -/
theorem crrRiskNeutralProb_mem_Icc_iff {r σ T : ℝ} {N : ℕ} (hσ : σ ≠ 0) (hN : N ≠ 0) :
    crrRiskNeutralProb r σ T N ∈ Set.Icc 0 1 ↔ r ^ 2 * T ≤ σ ^ 2 * N := by
  rcases le_or_gt T 0 with hT | hT
  · have hsq : Real.sqrt (T / N) = 0 :=
      Real.sqrt_eq_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hT (Nat.cast_nonneg N))
    have hq : crrRiskNeutralProb r σ T N = 0 := by
      simp [crrRiskNeutralProb_def, crrDownReturn_def, crrUpReturn_def, hsq]
    have hle : r ^ 2 * T ≤ σ ^ 2 * N :=
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg r) hT).trans
        (mul_nonneg (sq_nonneg σ) (Nat.cast_nonneg N))
    simp [hq, hle]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  have hTN : 0 < T / N := div_pos hT hNpos
  have hx : σ * Real.sqrt (T / N) ≠ 0 := mul_ne_zero hσ (Real.sqrt_pos.mpr hTN).ne'
  rw [crrRiskNeutralProb_eq, crrRiskNeutralProb_mem_Icc_aux hx, ← sq_le_sq, mul_pow,
    Real.sq_sqrt hTN.le, mul_div_assoc, mul_pow, pow_two (T / N), ← mul_assoc,
    mul_le_mul_iff_left₀ hTN, ← mul_div_assoc, div_le_iff₀ hNpos]

private lemma card_filter_lt_eq_min (N t : ℕ) :
    (univ.filter fun k : Fin N ↦ (k : ℕ) < t).card = min t N := by
  rw [← card_range (min t N)]
  refine card_bij (fun k _ ↦ (k : ℕ)) (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h) (fun n hn ↦ ?_)
  · simp only [mem_filter, mem_univ, true_and] at hk
    exact mem_range.mpr (lt_min hk k.isLt)
  · rw [mem_range, lt_min_iff] at hn
    exact ⟨⟨n, hn.right⟩, by simp [hn.left], rfl⟩

/-- For `0 ≤ p ≤ 1`, the mean of the discounted tree price at time `t` under `crrMeasure N p` is
`s * (p * (1 + b) + (1 - p) * (1 + a)) ^ min t N`. -/
theorem integral_crrPrice {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (N : ℕ) (s a b : ℝ) (t : ℕ)
    (i : Fin 1) :
    ∫ ω, crrPrice N s a b t ω i ∂crrMeasure N p =
      s * (p * (1 + b) + (1 - p) * (1 + a)) ^ min t N := by
  rw [integral_crrMeasure hp₀ hp₁]
  have hrew : ∀ ω : Fin N → Bool,
      (∏ k : Fin N, if ω k then p else 1 - p) * crrPrice N s a b t ω i =
        s * ∏ k : Fin N, (if ω k then p else 1 - p) *
          (if (k : ℕ) < t then (if ω k then 1 + b else 1 + a) else 1) := fun ω ↦ by
    rw [crrPrice_def, prod_mul_distrib, ← prod_filter (p := fun k : Fin N ↦ (k : ℕ) < t)]
    ring
  simp_rw [hrew, ← mul_sum, ← Fintype.prod_sum (fun (k : Fin N) (x : Bool) ↦
    (if x then p else 1 - p) * (if (k : ℕ) < t then (if x then 1 + b else 1 + a) else 1))]
  congr 1
  have hbool : ∀ k : Fin N,
      (∑ x : Bool, (if x then p else 1 - p) *
        (if (k : ℕ) < t then (if x then 1 + b else 1 + a) else 1)) =
        if (k : ℕ) < t then p * (1 + b) + (1 - p) * (1 + a) else 1 := fun k ↦ by
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    split_ifs <;> ring
  simp_rw [hbool, prod_ite, prod_const_one, mul_one, prod_const, card_filter_lt_eq_min]

/-- For `0 ≤ p ≤ 1` and `N ≤ t`, the mean of the discounted terminal price under `crrMeasure N p`
is `s * (p * (1 + b) + (1 - p) * (1 + a)) ^ N`. -/
theorem integral_crrPrice_of_le {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (N : ℕ) (s a b : ℝ) {t : ℕ}
    (ht : N ≤ t) (i : Fin 1) :
    ∫ ω, crrPrice N s a b t ω i ∂crrMeasure N p =
      s * (p * (1 + b) + (1 - p) * (1 + a)) ^ N := by
  rw [integral_crrPrice hp₀ hp₁, min_eq_right ht]

/-- Whenever `b ≠ a` and `0 ≤ q ≤ 1`, the discounted price at every date `t` has risk-neutral
expectation equal to the initial spot `s`. -/
theorem integral_crrPrice_crrRiskNeutralProb {r σ T : ℝ} {N : ℕ}
    (h : crrUpReturn r σ T N ≠ crrDownReturn r σ T N)
    (hq₀ : 0 ≤ crrRiskNeutralProb r σ T N) (hq₁ : crrRiskNeutralProb r σ T N ≤ 1)
    (s : ℝ) (t : ℕ) (i : Fin 1) :
    ∫ ω, crrPrice N s (crrDownReturn r σ T N) (crrUpReturn r σ T N) t ω i
      ∂crrMeasure N (crrRiskNeutralProb r σ T N) = s := by
  rw [integral_crrPrice hq₀ hq₁, crrRiskNeutralProb_mul_one_add_add_one_sub_mul h, one_pow,
    mul_one]

/-- Whenever `b ≠ a` and `0 ≤ q ≤ 1`, the tree price of the stock payoff `id` is the initial
spot `s`. -/
theorem crrEuropeanPrice_id {r σ T : ℝ} {N : ℕ}
    (h : crrUpReturn r σ T N ≠ crrDownReturn r σ T N)
    (hq₀ : 0 ≤ crrRiskNeutralProb r σ T N) (hq₁ : crrRiskNeutralProb r σ T N ≤ 1) (s : ℝ) :
    crrEuropeanPrice id s r σ T N = s := by
  rw [crrEuropeanPrice_def]
  simp only [id_eq, integral_const_mul, integral_crrPrice_crrRiskNeutralProb h hq₀ hq₁, ← mul_assoc,
    ← Real.exp_add]
  simp

/-- **Put–call parity in the tree.** Whenever `b ≠ a` and `0 ≤ q ≤ 1`, the European call price
minus the European put price at strike `K` equals `s - K * exp (-r * T)`. -/
theorem crrEuropeanPrice_call_sub_put {r σ T : ℝ} {N : ℕ}
    (h : crrUpReturn r σ T N ≠ crrDownReturn r σ T N)
    (hq₀ : 0 ≤ crrRiskNeutralProb r σ T N) (hq₁ : crrRiskNeutralProb r σ T N ≤ 1) (s K : ℝ) :
    crrEuropeanPrice (fun x ↦ (x - K)⁺) s r σ T N -
      crrEuropeanPrice (fun x ↦ (K - x)⁺) s r σ T N = s - K * Real.exp (-r * T) := by
  have := isProbabilityMeasure_crrMeasure (T := N) hq₀ hq₁
  rw [crrEuropeanPrice_def, crrEuropeanPrice_def, ← mul_sub,
    ← integral_sub .of_finite .of_finite]
  have hpay : ∀ x : ℝ, (x - K)⁺ - (K - x)⁺ = x - K := fun x ↦ by
    rw [posPart_def, posPart_def]
    rcases le_total x K with hx | hx
    · rw [max_eq_right (sub_nonpos.mpr hx), max_eq_left (sub_nonneg.mpr hx)]
      ring
    · rw [max_eq_left (sub_nonneg.mpr hx), max_eq_right (sub_nonpos.mpr hx)]
      ring
  simp_rw [hpay]
  rw [integral_sub .of_finite (integrable_const K), integral_const_mul,
    integral_crrPrice_crrRiskNeutralProb h hq₀ hq₁, integral_const, probReal_univ, one_smul,
    mul_sub, ← mul_assoc, ← Real.exp_add]
  simp [mul_comm]

/-! ### Checks and sharpness examples -/

/-- Check: for `σ = log 2`, `T = 2`, `N = 2`, `r = 0`, the risk-neutral probability is `1 / 3`,
the log-return takes the values `2 log 2`, `0`, `-2 log 2`, its mean is `-(2 / 3) log 2`, and its
variance is `(16 / 9) (log 2)²`. -/
example :
    crrRiskNeutralProb 0 (Real.log 2) 2 2 = 1 / 3 ∧
      crrLogReturn 0 (Real.log 2) 2 2 ![true, true] = 2 * Real.log 2 ∧
      crrLogReturn 0 (Real.log 2) 2 2 ![true, false] = 0 ∧
      crrLogReturn 0 (Real.log 2) 2 2 ![false, false] = -(2 * Real.log 2) ∧
      ∫ ω, crrLogReturn 0 (Real.log 2) 2 2 ω ∂crrMeasure 2 (1 / 3) = -(2 / 3) * Real.log 2 ∧
      variance (crrLogReturn 0 (Real.log 2) 2 2) (crrMeasure 2 (1 / 3)) =
        (16 / 9) * Real.log 2 ^ 2 := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hq : crrRiskNeutralProb 0 (Real.log 2) 2 2 = 1 / 3 := by
    rw [crrRiskNeutralProb_eq]
    norm_num [Real.exp_log h2, Real.exp_neg]
  refine ⟨hq, ?_, ?_, ?_, ?_, ?_⟩
  · rw [crrLogReturn_eq_sum (by decide), Fin.sum_univ_two]; norm_num; ring
  · rw [crrLogReturn_eq_sum (by decide), Fin.sum_univ_two]; norm_num
  · rw [crrLogReturn_eq_sum (by decide), Fin.sum_univ_two]; norm_num; ring
  · rw [integral_crrLogReturn (by decide) (by norm_num) (by norm_num)]; norm_num; ring
  · rw [variance_crrLogReturn_of_nonneg (by decide) (by norm_num) (by norm_num) (by norm_num)]
    ring

/-- Check: for `σ = log 2`, `T = 2`, `N = 2`, `r = log (5 / 4)`, `s = 1`, `K = 1`, we have
`q = 1 / 2`, the call price is `12 / 25`, the put price is `3 / 25`, and put–call parity
`12 / 25 - 3 / 25 = 1 - exp (-2 log (5 / 4))` holds. -/
example :
    crrRiskNeutralProb (Real.log (5 / 4)) (Real.log 2) 2 2 = 1 / 2 ∧
      crrEuropeanPrice (fun x ↦ (x - 1)⁺) 1 (Real.log (5 / 4)) (Real.log 2) 2 2 = 12 / 25 ∧
      crrEuropeanPrice (fun x ↦ (1 - x)⁺) 1 (Real.log (5 / 4)) (Real.log 2) 2 2 = 3 / 25 := by
  have hq : crrRiskNeutralProb (Real.log (5 / 4)) (Real.log 2) 2 2 = 1 / 2 := by
    rw [crrRiskNeutralProb_eq]
    norm_num [Real.exp_log, Real.exp_neg]
  have hS : ∀ ω : Fin 2 → Bool,
      Real.exp (Real.log (5 / 4) * 2) *
        crrPrice 2 1 (crrDownReturn (Real.log (5 / 4)) (Real.log 2) 2 2)
          (crrUpReturn (Real.log (5 / 4)) (Real.log 2) 2 2) 2 ω 0 =
        Real.exp ((if ω 0 then Real.log 2 else -Real.log 2) +
          (if ω 1 then Real.log 2 else -Real.log 2)) := fun ω ↦ by
    rw [exp_mul_crrPrice_one_eq_exp_sum (by decide), Fin.sum_univ_two]
    norm_num
  have hdisc : Real.exp (-Real.log (5 / 4) * 2) = 16 / 25 := by
    rw [show -Real.log (5 / 4) * 2 = -(Real.log (5 / 4) + Real.log (5 / 4)) by ring,
      Real.exp_neg, Real.exp_add, Real.exp_log (by norm_num)]
    norm_num
  have hcall : crrEuropeanPrice (fun x ↦ (x - 1)⁺) 1 (Real.log (5 / 4)) (Real.log 2) 2 2 =
      12 / 25 := by
    rw [crrEuropeanPrice_def, hq, hdisc, integral_crrMeasure (by norm_num) (by norm_num)]
    simp_rw [hS, Fin.prod_univ_two]
    have hsum : ∑ ω : Fin 2 → Bool,
        ((if ω 0 then (1 / 2 : ℝ) else 1 - 1 / 2) * (if ω 1 then 1 / 2 else 1 - 1 / 2)) *
          (Real.exp ((if ω 0 then Real.log 2 else -Real.log 2) +
            (if ω 1 then Real.log 2 else -Real.log 2)) - 1)⁺ =
        ∑ p : Bool × Bool,
          ((if p.fst then (1 / 2 : ℝ) else 1 - 1 / 2) * (if p.snd then 1 / 2 else 1 - 1 / 2)) *
            (Real.exp ((if p.fst then Real.log 2 else -Real.log 2) +
              (if p.snd then Real.log 2 else -Real.log 2)) - 1)⁺ :=
      Fintype.sum_equiv (piFinTwoEquiv fun _ ↦ Bool) _ _ fun _ ↦ rfl
    rw [hsum, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    norm_num [Real.exp_add, Real.exp_neg, Real.exp_log, posPart_def]
  have hne : crrUpReturn (Real.log (5 / 4)) (Real.log 2) 2 2 ≠
      crrDownReturn (Real.log (5 / 4)) (Real.log 2) 2 2 := by
    rw [crrUpReturn_ne_crrDownReturn_iff]
    norm_num [Real.log_pos]
  have hpar := crrEuropeanPrice_call_sub_put hne (by rw [hq]; norm_num) (by rw [hq]; norm_num) 1 1
  rw [hcall, hdisc] at hpar
  exact ⟨hq, hcall, by linarith⟩

/-- Sharpness of `N ≠ 0`: at `N = 0` with `r = σ = T = 1`, `crrLogReturn` and its mean equal `1`
rather than `0`. -/
example :
    crrLogReturn 1 1 1 0 Fin.elim0 = 1 ∧
      ∫ ω, crrLogReturn 1 1 1 0 ω ∂crrMeasure 0 (1 / 2) ≠
        (0 : ℕ) * (1 * Real.sqrt (1 / (0 : ℕ))) * (2 * (1 / 2 : ℝ) - 1) := by
  have := isProbabilityMeasure_crrMeasure (T := 0) (q := 1 / 2) (by norm_num) (by norm_num)
  have h0 : crrLogReturn 1 1 1 0 = fun _ ↦ 1 := funext fun ω ↦ by simp
  rw [h0, integral_const, probReal_univ]
  simp

/-- Sharpness of `p ≤ 1`: at `p = 2 > 1` with `N = 1`, `r = 0`, `σ = T = 1`, the clipped measure
gives mean `2 ≠ 3` and variance `2 ≠ -8`. -/
example :
    ∫ ω, crrLogReturn 0 1 1 1 ω ∂crrMeasure 1 2 ≠
        (1 : ℕ) * (1 * Real.sqrt (1 / (1 : ℕ))) * (2 * (2 : ℝ) - 1) ∧
      variance (crrLogReturn 0 1 1 1) (crrMeasure 1 2) ≠
        (1 : ℕ) * (1 * Real.sqrt (1 / (1 : ℕ))) ^ 2 * (4 * (2 : ℝ) * (1 - 2)) := by
  have := isFiniteMeasure_crrMeasure 1 2
  have hval : ∀ ω : Fin 1 → Bool, crrLogReturn 0 1 1 1 ω = if ω 0 then 1 else -1 := fun ω ↦ by
    rw [crrLogReturn_eq_sum (by decide), Fin.sum_univ_one]
    norm_num
  have hint : ∫ ω, crrLogReturn 0 1 1 1 ω ∂crrMeasure 1 2 = 2 := by
    rw [integral_fintype Integrable.of_finite]
    simp_rw [Measure.real_def, crrMeasure_singleton, hval, Fin.prod_univ_one]
    have hsum : ∑ ω : Fin 1 → Bool,
        (ENNReal.ofReal (if ω 0 then (2 : ℝ) else 1 - 2)).toReal •
          (if ω 0 then (1 : ℝ) else -1) =
        ∑ b : Bool, (ENNReal.ofReal (if b then (2 : ℝ) else 1 - 2)).toReal •
          (if b then (1 : ℝ) else -1) :=
      Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _ _ fun _ ↦ rfl
    rw [hsum, Fintype.sum_bool]
    have hneg : ENNReal.ofReal (1 - (2 : ℝ)) = 0 := ENNReal.ofReal_eq_zero.mpr (by norm_num)
    simp only [↓reduceIte, Bool.false_eq_true, hneg]
    norm_num
  refine ⟨by rw [hint]; norm_num, ?_⟩
  have hnn : 0 ≤ variance (crrLogReturn 0 1 1 1) (crrMeasure 1 2) := variance_nonneg _ _
  norm_num
  linarith

/-- Sharpness of `b ≠ a` and `q ≤ 1` in `integral_crrPrice_crrRiskNeutralProb`:
(1) at `σ = 0`, `r = T = N = s = 1`, `q = 0 ∈ [0, 1]` yet the expected discounted price is
`exp (-1) ≠ 1`;
(2) at `r = log 4`, `σ = log 2`, `T = N = s = 1`, `b ≠ a` yet `q = 7 / 3 > 1` and the expected
discounted price is `7 / 6 ≠ 1`. -/
example :
    ∫ ω, crrPrice 1 1 (crrDownReturn 1 0 1 1) (crrUpReturn 1 0 1 1) 1 ω 0
        ∂crrMeasure 1 (crrRiskNeutralProb 1 0 1 1) ≠ 1 ∧
      ∫ ω, crrPrice 1 1 (crrDownReturn (Real.log 4) (Real.log 2) 1 1)
          (crrUpReturn (Real.log 4) (Real.log 2) 1 1) 1 ω 0
        ∂crrMeasure 1 (crrRiskNeutralProb (Real.log 4) (Real.log 2) 1 1) ≠ 1 := by
  constructor
  · have hq : crrRiskNeutralProb 1 0 1 1 = 0 := by
      simp [crrRiskNeutralProb_def, crrDownReturn_def, crrUpReturn_def]
    rw [hq, integral_crrPrice le_rfl zero_le_one]
    simp [crrDownReturn_def]
  · have hq : crrRiskNeutralProb (Real.log 4) (Real.log 2) 1 1 = 7 / 3 := by
      rw [crrRiskNeutralProb_eq]
      norm_num [Real.exp_log, Real.exp_neg]
    have ha : 1 + crrDownReturn (Real.log 4) (Real.log 2) 1 1 = 1 / 8 := by
      rw [crrDownReturn_def]; norm_num [Real.exp_sub, Real.exp_neg, Real.exp_log]
    have hb : 1 + crrUpReturn (Real.log 4) (Real.log 2) 1 1 = 1 / 2 := by
      rw [crrUpReturn_def]; norm_num [Real.exp_sub, Real.exp_log]
    have := isFiniteMeasure_crrMeasure 1 (7 / 3)
    rw [hq, integral_fintype Integrable.of_finite]
    simp_rw [Measure.real_def, crrMeasure_singleton, crrPrice_of_le _ _ _ le_rfl,
      Fin.prod_univ_one, one_mul, ha, hb]
    have hsum : ∑ ω : Fin 1 → Bool,
        (ENNReal.ofReal (if ω 0 then (7 / 3 : ℝ) else 1 - 7 / 3)).toReal •
          (if ω 0 then (1 / 2 : ℝ) else 1 / 8) =
        ∑ b : Bool, (ENNReal.ofReal (if b then (7 / 3 : ℝ) else 1 - 7 / 3)).toReal •
          (if b then (1 / 2 : ℝ) else 1 / 8) :=
      Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _ _ fun _ ↦ rfl
    rw [hsum, Fintype.sum_bool]
    have hneg : ENNReal.ofReal (1 - (7 / 3 : ℝ)) = 0 := ENNReal.ofReal_eq_zero.mpr (by norm_num)
    simp only [↓reduceIte, Bool.false_eq_true, hneg]
    norm_num

/-- Sharpness of `0 ≤ T` in `variance_crrLogReturn_of_nonneg`: at `T = -1`, `σ = 1`, `N = 1`,
`p = 1 / 2`, the variance is `0` while `σ ^ 2 * T * (4 * p * (1 - p)) = -1`. -/
example :
    variance (crrLogReturn 0 1 (-1) 1) (crrMeasure 1 (1 / 2)) ≠
      (1 : ℝ) ^ 2 * (-1) * (4 * (1 / 2) * (1 - 1 / 2)) := by
  rw [variance_crrLogReturn (by norm_num) (by norm_num)]
  norm_num [Real.sqrt_eq_zero_of_nonpos]

end TauCeti.Finance
