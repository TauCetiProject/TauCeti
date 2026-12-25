/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.LabelEntropy
public import TauCeti.MeasureTheory.Integral.Bochner.Fintype
import TauCeti.Analysis.MeanInequalities.LogSum
import TauCeti.MeasureTheory.Measure.Real

/-!
# Weighted finite-label entropy

The entropy of a finite measurable label plus the mean of weights evaluated at that label
is bounded by the log-sum-exp of the weights (`TauCeti.labelEntropy_add_integral_le_log_sum_exp`).

When the exponentials of the weights are bounded by `K` times the masses of the fibers under a
second probability `μ`, shifting the weights on a union `C` of fibers by `-log μ(C)` gives
`H_ν(ℓ) + ∫ a dν ≤ log (2 K) + ν(C) log μ(C)`
(`TauCeti.labelEntropy_add_integral_le_log_add_mul_log`). This is the counting step of Bowen's
proof that equilibrium states are absolutely continuous with respect to a Gibbs measure.
-/

public section

open MeasureTheory Real Set

namespace TauCeti

/-- The finite Gibbs variational bound for an arbitrary finite measurable label. -/
theorem labelEntropy_add_integral_le_log_sum_exp {X ι : Type*}
    [MeasurableSpace X] [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {μ : Measure X} [IsProbabilityMeasure μ] {a : X → ι} (ha : Measurable a) (w : ι → ℝ) :
    labelEntropy μ a + (∫ x, w (a x) ∂μ) ≤ log (∑ i, exp (w i)) := by
  let p : ι → ℝ := fun i ↦ μ.real (a ⁻¹' {i})
  have hp : ∑ i, p i = 1 :=
    sum_measureReal_preimage_singleton_eq_one fun i ↦ ha (measurableSet_singleton i)
  have h := neg_log_sum_le_sum_mul_log_div (fun i ↦ exp_pos (w i))
    (mem_simplex_iff.2 ⟨fun _ ↦ measureReal_nonneg, hp⟩ : p ∈ simplex ι)
  have he (i : ι) : p i * log (p i / exp (w i)) =
      -(negMulLog (p i) + p i * w i) := by
    rcases eq_or_ne (p i) 0 with h0 | h0
    · simp [h0]
    rw [log_div h0 (exp_ne_zero _), log_exp, negMulLog]
    ring
  simp_rw [he] at h
  rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, neg_le_neg_iff] at h
  rw [labelEntropy_def, integral_comp_eq_sum_measureReal_preimage_singleton ha.aemeasurable]
  exact h

/-- The weights `a i`, shifted by `-log μ(C)` on a union `C` of fibers, have exponential sum at
most `2 K` when `exp (a i) ≤ K μ(ℓ⁻¹{i})`. -/
private theorem sum_exp_add_ite_le {X ι : Type*} [MeasurableSpace X] [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {μ : Measure X} [IsProbabilityMeasure μ]
    {ℓ : X → ι} (hℓ : Measurable ℓ) {a : ι → ℝ} {K : ℝ}
    (ha : ∀ i, exp (a i) ≤ K * μ.real (ℓ ⁻¹' {i})) (J : Finset ι) :
    ∑ i, exp (a i + if i ∈ J then -log (μ.real (ℓ ⁻¹' J)) else 0) ≤ 2 * K := by
  have hfib (i : ι) : MeasurableSet (ℓ ⁻¹' {i}) := hℓ (measurableSet_singleton i)
  set c := -log (μ.real (ℓ ⁻¹' J)) with hc
  have hK : 0 ≤ K := by
    obtain ⟨x⟩ := nonempty_of_isProbabilityMeasure μ
    have h₁ := (exp_pos (a (ℓ x))).trans_le (ha (ℓ x))
    have h₂ : 0 ≤ μ.real (ℓ ⁻¹' {ℓ x}) := measureReal_nonneg
    by_contra hneg
    nlinarith
  -- The shift makes the fibers in `C` carry total weight at most `1`.
  have hc₁ : exp c * μ.real (ℓ ⁻¹' J) ≤ 1 := by
    rcases (measureReal_nonneg (μ := μ) (s := ℓ ⁻¹' J)).eq_or_lt with h0 | hJ
    · rw [← h0, mul_zero]
      exact zero_le_one
    · rw [hc, exp_neg, exp_log hJ, inv_mul_cancel₀ hJ.ne']
  have h₁ : ∑ i ∈ J, exp (a i + if i ∈ J then c else 0) ≤ K * μ.real (ℓ ⁻¹' J) * exp c := by
    rw [← sum_measureReal_preimage_singleton J fun i _ ↦ hfib i, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [ite_eq_left hi, exp_add]
    exact mul_le_mul_of_nonneg_right (ha i) (exp_pos c).le
  have h₂ : ∑ i ∈ Jᶜ, exp (a i + if i ∈ J then c else 0) ≤ K * μ.real (ℓ ⁻¹' ↑Jᶜ) := by
    rw [← sum_measureReal_preimage_singleton Jᶜ fun i _ ↦ hfib i, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [ite_eq_right (Finset.mem_compl.1 hi), add_zero]
    exact ha i
  rw [← Finset.sum_add_sum_compl J]
  linarith [mul_le_mul_of_nonneg_left hc₁ hK,
    mul_le_mul_of_nonneg_left (measureReal_le_one (μ := μ) (s := ℓ ⁻¹' ↑Jᶜ)) hK]

/-- **The weighted counting estimate.** Let `ℓ` be a finite measurable label, `ν` and `μ`
probabilities, and `a i` weights with `exp (a i) ≤ K μ(ℓ⁻¹{i})`. For every union `C` of fibers,
the entropy of `ℓ` under `ν` plus the mean weight is at most `log (2 K) + ν(C) log μ(C)`. -/
theorem labelEntropy_add_integral_le_log_add_mul_log {X ι : Type*} [MeasurableSpace X]
    [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] {ν μ : Measure X}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] {ℓ : X → ι} (hℓ : Measurable ℓ)
    {a : ι → ℝ} {K : ℝ} (ha : ∀ i, exp (a i) ≤ K * μ.real (ℓ ⁻¹' {i})) (J : Finset ι) :
    labelEntropy ν ℓ + ∫ x, a (ℓ x) ∂ν ≤
      log (2 * K) + ν.real (ℓ ⁻¹' J) * log (μ.real (ℓ ⁻¹' J)) := by
  classical
  have hfib (i : ι) : MeasurableSet (ℓ ⁻¹' {i}) := hℓ (measurableSet_singleton i)
  -- Shift the weights on `J` by `c = -log μ(C)`, and apply the finite Gibbs variational bound.
  set c := -log (μ.real (ℓ ⁻¹' J)) with hc
  have h := labelEntropy_add_integral_le_log_sum_exp (μ := ν) hℓ
    fun i ↦ a i + if i ∈ J then c else 0
  have hint : ∫ x, (a (ℓ x) + if ℓ x ∈ J then c else 0) ∂ν =
      ∫ x, a (ℓ x) ∂ν + c * ν.real (ℓ ⁻¹' J) := by
    rw [integral_comp_eq_sum_measureReal_preimage_singleton hℓ.aemeasurable
        (fun i ↦ a i + if i ∈ J then c else 0),
      integral_comp_eq_sum_measureReal_preimage_singleton hℓ.aemeasurable a,
      ← sum_measureReal_preimage_singleton J fun i _ ↦ hfib i]
    simp only [smul_eq_mul, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
      Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_mul, mul_comm c]
  have hlog : log (∑ i, exp (a i + if i ∈ J then c else 0)) ≤ log (2 * K) :=
    log_le_log (Finset.sum_pos (fun i _ ↦ exp_pos _)
      ⟨ℓ (nonempty_of_isProbabilityMeasure ν).some, Finset.mem_univ _⟩)
      (sum_exp_add_ite_le hℓ ha J)
  rw [hint, hc] at h
  linarith [h.trans hlog]

end TauCeti
