/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LocalLimit.Stable.StableSummands
import TauCeti.Probability.Distributions.Cauchy.Basic
import TauCeti.Probability.Distributions.Stable.Classification
import TauCeti.Probability.Distributions.Stable.Operations
import TauCeti.Probability.Independence.Basic

/-!
# Examples for the local limit theorem for stable summands

* A stable law of positive scale is not a lattice law, as Stone's theorem requires.
* **Cauchy summands.** For independent standard Cauchy variables, `n P(x ≤ Sₙ ≤ x + h)` differs
  from `h / (π (1 + (x / n)²))` by at most `h² / (2 π n)`. On `[n, n + 1]` the left side is
  `(n / π) (arctan (1 + 1 / n) - arctan 1)`.
* **Normal summands.** For independent normal variables with mean `0` and variance `v > 0`,
  `√n P(x ≤ Sₙ ≤ x + h)` differs from `h` times the normal density at `x / √n` by at most
  `h² / (2 π v √n)`.
* **Index one with skewness.** For `α = β = 1`, scale one and location zero, the probability of
  `[b n + n y, b n + n y + h]` with `b n = (2 / π) n log n`, times `n`, tends to `h g(y)`.
* **Scale zero.** For constant summands `X i = m` the interval `[n m, n m + h]` has probability `1`,
  so the normalized probability `n ^ (1 / α)` tends to infinity while the density is `0`.
-/

open MeasureTheory ProbabilityTheory Filter Set TauCeti.Probability
open scoped NNReal Real Topology

namespace TauCeti.Examples.LocalLimitStableSummands

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- A stable law of positive scale is not a lattice law. -/
example {α β : ℝ} (hα : α ∈ Ioc 0 2) (hβ : |β| ≤ 1) {s : ℝ≥0} (hs : 0 < s) (m : ℝ) :
    ¬ (stableMeasure α β s m).IsLatticeLaw :=
  (isStableLawWithIndex_stableMeasure hα hβ hs m).isStableLaw.not_isLatticeLaw

/-- Standard Cauchy summands: the explicit error bound. -/
example {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (cauchyMeasure 0 1) P)
    {n : ℕ} (hn : n ≠ 0) (x : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    |n * P.real {ω | ∑ i ∈ Finset.range n, X i ω ∈ Icc x (x + h)} -
      h * (π * (1 + (x / n) ^ 2))⁻¹| ≤ h ^ 2 / (2 * π * n) := by
  simp_rw [← stableMeasure_one_zero] at hlaw
  have hbound := hindep.abs_mul_measureReal_sum_mem_Icc_sub_stablePDFReal_le hlaw one_pos
    (Finset.nonempty_range_iff.2 hn) x hh
  simp only [Finset.card_range, inv_one, Real.rpow_one, stablePDFReal_one_zero,
    stableCentering_zero_skew_zero_location, sub_zero, cauchyPDFReal_def, div_one, Real.Gamma_two,
    NNReal.coe_one, mul_one, one_pow] at hbound
  convert hbound using 1
  · rw [mul_inv, add_comm 1]
  · field_simp

/-- Standard Cauchy summands: the probability of `[n, n + 1]`, from the Cauchy cdf. -/
example {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (cauchyMeasure 0 1) P)
    {n : ℕ} (hn : n ≠ 0) :
    n * P.real {ω | ∑ i ∈ Finset.range n, X i ω ∈ Icc (n : ℝ) (n + 1)} =
      n / π * (Real.arctan (1 + 1 / n) - Real.arctan 1) := by
  simp_rw [← stableMeasure_one_zero] at hlaw
  have hZ := hindep.hasLaw_finset_sum_sub_div_stableMeasure hlaw (Finset.nonempty_range_iff.2 hn)
  simp only [Finset.card_range, inv_one, Real.rpow_one, stableCentering_zero_skew_zero_location,
    sub_zero, stableMeasure_one_zero] at hZ
  have hn0 : (0 : ℝ) < n := by positivity
  have hset : {ω | ∑ i ∈ Finset.range n, X i ω ∈ Icc (n : ℝ) (n + 1)} =
      (fun ω ↦ (∑ i ∈ Finset.range n, X i ω) / n) ⁻¹' Icc 1 (1 + 1 / n) := by
    ext ω
    simp [le_div_iff₀ hn0, div_le_iff₀ hn0, add_mul, hn]
  have hmass : P.real {ω | ∑ i ∈ Finset.range n, X i ω ∈ Icc (n : ℝ) (n + 1)} =
      (cauchyMeasure 0 1).real (Icc 1 (1 + 1 / n)) := by
    rw [hset, ← map_measureReal_apply_of_aemeasurable hZ.aemeasurable measurableSet_Icc, hZ.map_eq]
  have hatom : cauchyMeasure 0 1 {(1 : ℝ)} = 0 := by
    rw [← stableMeasure_one_zero, stableMeasure_singleton one_pos]
  rw [hmass, ← measureReal_congr (Ioc_ae_eq_Icc' hatom),
    Measure.measureReal_Ioc_eq_cdf_sub _ (by simp)]
  simp only [cdf_cauchyMeasure_of_scale_ne_zero 0 one_ne_zero, sub_zero, NNReal.coe_one, div_one]
  ring

/-- Normal summands: the explicit error bound. -/
example {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) {v : ℝ≥0} (hv : 0 < v)
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal 0 v) P) {n : ℕ} (hn : n ≠ 0) (x : ℝ) {h : ℝ}
    (hh : 0 ≤ h) :
    |√n * P.real {ω | ∑ i ∈ Finset.range n, X i ω ∈ Icc x (x + h)} -
      h * gaussianPDFReal 0 v (x / √n)| ≤ h ^ 2 / (2 * π * v * √n) := by
  have hs : 2 * NNReal.sqrt (v / 2) ^ 2 = v := by
    rw [NNReal.sq_sqrt, mul_div_cancel₀ _ two_ne_zero]
  have hs' : 2 * (NNReal.sqrt (v / 2) : ℝ) ^ 2 = v := by exact_mod_cast hs
  have hβ : |(0 : ℝ)| ≤ 1 := by simp
  have hlaw' (i : ℕ) : HasLaw (X i) (stableMeasure 2 0 (NNReal.sqrt (v / 2)) 0) P := by
    simpa only [stableMeasure_two hβ, hs] using hlaw i
  have hbound := hindep.abs_mul_measureReal_sum_mem_Icc_sub_stablePDFReal_le hlaw' (by positivity)
    (Finset.nonempty_range_iff.2 hn) x hh
  simp only [Finset.card_range, stablePDFReal_two hβ, hs, stableCentering_zero_skew_zero_location,
    sub_zero, ← one_div, ← Real.sqrt_eq_rpow, div_self (two_ne_zero' ℝ), Real.Gamma_one] at hbound
  refine hbound.trans_eq ?_
  rw [← hs']
  field_simp

/-- At `α = β = 1` the limit holds along intervals that start at the logarithmic centering plus
`n y`. -/
example {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (stableMeasure 1 1 1 0) P) (y : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    Tendsto (fun n : ℕ ↦ n * P.real {ω | ∑ i ∈ Finset.range n, X i ω ∈
      Icc (2 / π * (n * Real.log n) + n * y) (2 / π * (n * Real.log n) + n * y + h)}) atTop
      (𝓝 (h * stablePDFReal 1 1 1 0 y)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hindep.localLimit_Icc_stableMeasure hlaw one_pos h _ (half_pos hε),
    eventually_ne_atTop 0] with n hn hn0
  have hn' := hn (2 / π * (n * Real.log n) + n * y) h ⟨hh, le_rfl⟩
  have hn0' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn0
  simp only [inv_one, Real.rpow_one, stableCentering_one, mul_one, NNReal.coe_one,
    add_sub_cancel_left, mul_div_cancel_left₀ y hn0'] at hn'
  exact hn'.trans_lt (half_lt_self hε)

/-- At scale zero the summands are independent constants, the sum is an atom of mass one and the
density vanishes, so the two sides differ by `n ^ (1 / α)`. The scale has to be positive. -/
example [IsProbabilityMeasure P] {α β m : ℝ} (hα : α ∈ Ioc 0 2) (hβ : |β| ≤ 1) :
    iIndepFun (fun (_ : ℕ) (_ : Ω) ↦ m) P ∧
      HasLaw (fun _ : Ω ↦ m) (stableMeasure α β 0 m) P ∧
      ∀ (n : ℕ) (h y : ℝ), 0 ≤ h →
        |(n : ℝ) ^ α⁻¹ * P.real {_ω | ∑ _i ∈ Finset.range n, m ∈ Icc (n * m) (n * m + h)} -
          h * stablePDFReal α β 0 m y| = (n : ℝ) ^ α⁻¹ := by
  refine ⟨iIndepFun_of_ae_eq_const_outside_subsingleton subsingleton_empty
      fun _ _ ↦ ⟨m, .rfl⟩,
    ⟨aemeasurable_const, by simp [stableMeasure_zero_scale hα hβ]⟩, fun n h y hh ↦ ?_⟩
  simp [hh, abs_of_nonneg (Real.rpow_nonneg n.cast_nonneg _)]

end TauCeti.Examples.LocalLimitStableSummands
