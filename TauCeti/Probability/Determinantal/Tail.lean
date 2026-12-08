/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Determinantal.PointProcess
import TauCeti.Analysis.SpecialFunctions.Exp.ENNReal.Series

/-!
# Exponential moments and tails of the counts of a determinantal point process

Let `N` be a determinantal point process with an almost everywhere positive semidefinite kernel
`K` with respect to `μ`, and let `W` be a bounded window (a measurable set with compact closure)
with `a = ∫_W K x x dμ`. The factorial moments of the count `N(W)` are dominated by those of a
Poisson variable of mean `a`, `𝔼 N(W)^{(j)} ≤ a ^ j`, where `n^{(j)}` is the falling factorial.
Summing the binomial expansion `(1 + s) ^ n = ∑ⱼ n^{(j)} s ^ j / j!` gives the bound
`𝔼 (1 + s) ^ N(W) ≤ ∑ⱼ (s a) ^ j / j!` on the probability generating function, which is
`exp (s a)` when `a` is finite, and Markov's inequality gives the tail bound
`P (k < N(W)) ≤ exp (s a) / (1 + s) ^ (k + 1)`. With `s = 1` the tail decays geometrically:
`P (k < N(W)) ≤ exp a * 2 ^ (-k)`.

## Main results

* `TauCeti.IsDeterminantal.lintegral_descFactorial_count_le_pow`: `𝔼 N(W)^{(j)} ≤ a ^ j`.
* `TauCeti.IsDeterminantal.lintegral_one_add_pow_count_le_tsum`:
  `𝔼 (1 + s) ^ N(W) ≤ ∑ⱼ (s a) ^ j / j!` for `s : ℝ≥0∞`, with no finiteness assumption.
* `TauCeti.IsDeterminantal.lintegral_one_add_pow_count_le_exp`: `𝔼 (1 + s) ^ N(W) ≤ exp (s a)` for
  finite `a`.
* `TauCeti.IsDeterminantal.measure_lt_count_le`:
  `P (k < N(W)) ≤ exp (s a) / (1 + s) ^ (k + 1)` for finite `a`.
* `TauCeti.IsDeterminantal.exponential_tail`: the exponential moment bound together with an
  exponential tail `P (k < N(W)) ≤ C exp (-c k)`, with `c > 0`.

## References

* F. Baccelli, B. Błaszczyszyn and M. Karray, *Random Measures, Point Processes, and Stochastic
  Geometry*, Inria (2020), Corollary 5.1.14, p. 233.
* J. B. Hough, M. Krishnapur, Y. Peres and B. Virág, *Zeros of Gaussian Analytic Functions and
  Determinantal Point Processes*, AMS University Lecture Series 51 (2009), Lemma 4.2.6 and
  (4.2.13), p. 52.
-/

public section

noncomputable section

open MeasureTheory Set Function
open scoped ENNReal NNReal

namespace TauCeti.IsDeterminantal

variable {Ω S 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace Ω] [TopologicalSpace S] [MeasurableSpace S]
  {P : Measure Ω} {N : Ω → PointMeasure S} {K : S → S → 𝕜} {μ : Measure S} [SigmaFinite μ]
  {W : Set S}

/-- **Domination of the factorial moments of a count.** For an almost everywhere positive
semidefinite kernel and a bounded window `W`, the `j`th factorial moment of the count of `W` is at
most `(∫_W K x x dμ) ^ j`, the `j`th factorial moment of a Poisson variable with the same mean. -/
theorem lintegral_descFactorial_count_le_pow (h : IsDeterminantal P N K μ)
    (hK : IsAEPSDKernel K μ) (hW : MeasurableSet W) (hWc : IsCompact (closure W)) (j : ℕ) :
    ∫⁻ ω, (((N ω).count W).toNat.descFactorial j : ℝ≥0∞) ∂P ≤
      (∫⁻ x in W, ENNReal.ofReal (RCLike.re (K x x)) ∂μ) ^ j := by
  have h1 := h.lintegral_factorialCountMoment_le_prod hK (m := 1) (n := j) (fun _ ↦ W)
    (fun _ ↦ 0) (fun _ ↦ hW) (fun _ ↦ hWc) Subsingleton.pairwise
  simpa [PointMeasure.factorialCountMoment_def] using h1

/-- **The probability generating function of a count.** For an almost everywhere positive
semidefinite kernel, a bounded window `W` and `s : ℝ≥0∞`,
`𝔼 (1 + s) ^ N(W) ≤ ∑ⱼ (s a) ^ j / j!` with `a = ∫_W K x x dμ`. The right side is infinite when
`s a` is. -/
theorem lintegral_one_add_pow_count_le_tsum (h : IsDeterminantal P N K μ)
    (hK : IsAEPSDKernel K μ) (hW : MeasurableSet W) (hWc : IsCompact (closure W)) (s : ℝ≥0∞) :
    ∫⁻ ω, (1 + s) ^ ((N ω).count W).toNat ∂P ≤
      ∑' j : ℕ, (s * ∫⁻ x in W, ENNReal.ofReal (RCLike.re (K x x)) ∂μ) ^ j / j.factorial := by
  have hmeas (j : ℕ) : Measurable fun ω ↦ (((N ω).count W).toNat.descFactorial j : ℝ≥0∞) :=
    (Measurable.of_discrete (f := fun a : ℕ∞ ↦ (a.toNat.descFactorial j : ℝ≥0∞))).comp
      ((PointMeasure.measurable_count hW).comp h.measurable)
  simp_rw [ENNReal.one_add_pow_eq_tsum_descFactorial]
  rw [lintegral_tsum fun j ↦ ((hmeas j).mul_const _).aemeasurable]
  refine tsum_le_tsum fun j ↦ ?_
  rw [lintegral_mul_const _ (hmeas j), mul_pow, mul_comm (s ^ j), mul_div_assoc]
  gcongr
  exact h.lintegral_descFactorial_count_le_pow hK hW hWc j

/-- **Exponential moments of a count.** For an almost everywhere positive semidefinite kernel and
a bounded window `W` on which the diagonal has finite integral `a = ∫_W K x x dμ`,
`𝔼 (1 + s) ^ N(W) ≤ exp (s a)` for every `s ≥ 0`. -/
theorem lintegral_one_add_pow_count_le_exp (h : IsDeterminantal P N K μ)
    (hK : IsAEPSDKernel K μ) (hW : MeasurableSet W) (hWc : IsCompact (closure W))
    (hfin : ∫⁻ x in W, ENNReal.ofReal (RCLike.re (K x x)) ∂μ ≠ ∞) (s : ℝ≥0) :
    ∫⁻ ω, (1 + (s : ℝ≥0∞)) ^ ((N ω).count W).toNat ∂P ≤
      ENNReal.ofReal
        (Real.exp (s * (∫⁻ x in W, ENNReal.ofReal (RCLike.re (K x x)) ∂μ).toReal)) := by
  refine (h.lintegral_one_add_pow_count_le_tsum hK hW hWc s).trans_eq ?_
  rw [← ENNReal.tsum_ofReal_pow_div_factorial (by positivity),
    ENNReal.ofReal_mul s.coe_nonneg, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_toReal hfin]

/-- **The tail of a count.** For an almost everywhere positive semidefinite kernel and a bounded
window `W` on which the diagonal has finite integral `a = ∫_W K x x dμ`,
`P (k < N(W)) ≤ exp (s a) / (1 + s) ^ (k + 1)` for every `s ≥ 0`: Markov's inequality for
`(1 + s) ^ N(W)`. -/
theorem measure_lt_count_le (h : IsDeterminantal P N K μ)
    (hK : IsAEPSDKernel K μ) (hW : MeasurableSet W) (hWc : IsCompact (closure W))
    (hfin : ∫⁻ x in W, ENNReal.ofReal (RCLike.re (K x x)) ∂μ ≠ ∞) (s : ℝ≥0) (k : ℕ) :
    P {ω | (k : ℕ∞) < (N ω).count W} ≤
      ENNReal.ofReal
        (Real.exp (s * (∫⁻ x in W, ENNReal.ofReal (RCLike.re (K x x)) ∂μ).toReal)) /
          (1 + (s : ℝ≥0∞)) ^ (k + 1) := by
  have hmeas : Measurable fun ω ↦ (1 + (s : ℝ≥0∞)) ^ ((N ω).count W).toNat :=
    (Measurable.of_discrete (f := fun a : ℕ∞ ↦ (1 + (s : ℝ≥0∞)) ^ a.toNat)).comp
      ((PointMeasure.measurable_count hW).comp h.measurable)
  have hsub : {ω | (k : ℕ∞) < (N ω).count W} ⊆
      {ω | (1 + (s : ℝ≥0∞)) ^ (k + 1) ≤ (1 + (s : ℝ≥0∞)) ^ ((N ω).count W).toNat} := by
    intro ω hω
    have hlt : (k : ℕ∞) < (((N ω).count W).toNat : ℕ∞) := by
      rwa [ENat.natCast_toNat ((N ω).count_lt_top hWc).ne]
    exact mem_ofPred.2
      (pow_le_pow_right₀ le_self_add (Order.add_one_le_of_lt (Nat.cast_lt.1 hlt)))
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by finiteness)), mul_comm]
  calc (1 + (s : ℝ≥0∞)) ^ (k + 1) * P {ω | (k : ℕ∞) < (N ω).count W}
      ≤ (1 + (s : ℝ≥0∞)) ^ (k + 1) *
          P {ω | (1 + (s : ℝ≥0∞)) ^ (k + 1) ≤ (1 + (s : ℝ≥0∞)) ^ ((N ω).count W).toNat} := by
        gcongr
    _ ≤ ∫⁻ ω, (1 + (s : ℝ≥0∞)) ^ ((N ω).count W).toNat ∂P :=
        mul_meas_ge_le_lintegral hmeas _
    _ ≤ _ := h.lintegral_one_add_pow_count_le_exp hK hW hWc hfin s

/-- **Exponential moments and exponential tails of counts.** For a determinantal point process
with an almost everywhere positive semidefinite kernel and a bounded window `W` on which the
diagonal has finite integral `a = ∫_W K x x dμ`: `𝔼 (1 + s) ^ N(W) ≤ exp (s a)` for every
`s ≥ 0`, and the tail of the count decays exponentially, `P (k < N(W)) ≤ C exp (-c k)` for some
`c > 0` (here `c = log 2` and `C = exp a`). -/
theorem exponential_tail (h : IsDeterminantal P N K μ)
    (hK : IsAEPSDKernel K μ) (hW : MeasurableSet W) (hWc : IsCompact (closure W))
    (hfin : ∫⁻ x in W, ENNReal.ofReal (RCLike.re (K x x)) ∂μ ≠ ∞) :
    (∀ s : ℝ≥0, ∫⁻ ω, (1 + (s : ℝ≥0∞)) ^ ((N ω).count W).toNat ∂P ≤
      ENNReal.ofReal
        (Real.exp (s * (∫⁻ x in W, ENNReal.ofReal (RCLike.re (K x x)) ∂μ).toReal))) ∧
    ∃ c C : ℝ, 0 < c ∧ ∀ k : ℕ,
      P {ω | (k : ℕ∞) < (N ω).count W} ≤ ENNReal.ofReal (C * Real.exp (-(c * k))) := by
  refine ⟨h.lintegral_one_add_pow_count_le_exp hK hW hWc hfin, Real.log 2,
    Real.exp (∫⁻ x in W, ENNReal.ofReal (RCLike.re (K x x)) ∂μ).toReal,
    Real.log_pos one_lt_two, fun k ↦ ?_⟩
  refine (h.measure_lt_count_le hK hW hWc hfin 1 k).trans ?_
  have h2 : Real.exp (-(Real.log 2 * k)) = (2 ^ k)⁻¹ := by
    rw [Real.exp_neg, mul_comm, Real.exp_natCast_mul, Real.exp_log two_pos]
  rw [h2, ← div_eq_mul_inv, ENNReal.ofReal_div_of_pos (by positivity),
    ENNReal.ofReal_pow two_pos.le, ENNReal.ofReal_ofNat, NNReal.coe_one, one_mul,
    ENNReal.coe_one, one_add_one_eq_two]
  gcongr
  · norm_num
  · omega

end TauCeti.IsDeterminantal
