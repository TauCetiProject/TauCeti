/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.ResolventTransform.Expansion
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity

/-!
# Recovering moments from the resolvent transform

For a finite measure on the real line, an asymptotic expansion of the resolvent transform
to all orders on the positive imaginary axis forces all moments to exist and identifies them
with the coefficients. This is the moment recovery step of the Hamburger–Nevanlinna theorem.

The key operation is to replace the measure by `x² dμ`. The second-order remainder controls
its mass, and its transform has the original expansion with the first two coefficients removed.

## References

* K. Schmüdgen, *The Moment Problem*, Proposition 7.12, pp. 153–155.
-/

public section

open Complex Filter Finset
open scoped Topology

variable {s : ℕ → ℝ}

/-- Extract the coefficient of order `n` from a little-oh expansion along the imaginary axis. -/
theorem Complex.tendsto_mul_I_pow_mul_add_sum_of_tendsto {F : ℂ → ℂ} {n : ℕ}
    (h : Tendsto (fun y : ℝ ↦ (y : ℂ) ^ (n + 1) *
      (F (y * I) + ∑ k ∈ range (n + 1), (s k : ℂ) * (y * I)⁻¹ ^ (k + 1))) atTop (𝓝 0)) :
    Tendsto (fun y : ℝ ↦ (y * I) ^ (n + 1) *
      (F (y * I) + ∑ k ∈ range n, (s k : ℂ) * (y * I)⁻¹ ^ (k + 1))) atTop (𝓝 (-(s n : ℂ))) := by
  have ht := (h.const_mul (I ^ (n + 1))).sub_const (s n : ℂ)
  rw [mul_zero, zero_sub] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with y hy
  have hz : (y : ℂ) * I ≠ 0 := by simpa using hy
  rw [sum_range_succ, ← add_assoc, ← mul_assoc, mul_comm (I ^ _), ← mul_pow]
  rw [mul_add, mul_left_comm _ (s n : ℂ), inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hz)]
  simp

namespace MeasureTheory

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

private theorem integrable_sq_of_tendsto_resolventTransform_add_sum
    (h₀ : μ.real Set.univ = s 0)
    (h₂ : Tendsto (fun y : ℝ ↦ (y * I) ^ (2 + 1) *
      (resolventTransform μ (y * I) + ∑ k ∈ range 2, (s k : ℂ) * (y * I)⁻¹ ^ (k + 1)))
      atTop (𝓝 (-(s 2 : ℂ)))) :
    Integrable (fun x : ℝ ↦ x ^ 2) μ := by
  have ht : Tendsto (fun y : ℝ ↦ y ^ 2 * (μ.real Set.univ -
      y * (resolventTransform μ (y * I)).im)) atTop (𝓝 (s 2)) := by
    have hr := ((continuous_re.tendsto _).comp h₂).neg
    simp only [Function.comp_def, neg_re, ofReal_re, neg_neg] at hr
    refine hr.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with y hy
    have hz : (y : ℂ) * I ≠ 0 := by simpa using hy
    have he (z w : ℂ) (hz : z ≠ 0) :
        z ^ (2 + 1) * (w + ∑ k ∈ range 2, (s k : ℂ) * z⁻¹ ^ (k + 1)) =
          z ^ 3 * w + z ^ 2 * s 0 + z * s 1 := by
      norm_num [sum_range_succ]
      field_simp
      ring
    rw [he _ _ hz, h₀]
    simp [pow_succ]
    ring
  exact integrable_sq_of_eventually_mul_sub_mul_im_resolventTransform_le
    (ht.eventually_le_const (lt_add_one _))

/-- Multiplication of the measure by `x²` removes the mass and first moment terms
from the resolvent expansion and shifts the remaining orders down by two. -/
theorem resolventTransform_withDensity_sq (h₂ : Integrable (fun x : ℝ ↦ x ^ 2) μ)
    {z : ℂ} (hz : z.im ≠ 0) :
    resolventTransform (μ.withDensity fun x ↦ ENNReal.ofReal (x ^ 2)) z =
      z ^ 2 * (resolventTransform μ z +
        ∑ k ∈ range 2, ((∫ x, x ^ k ∂μ : ℝ) : ℂ) * z⁻¹ ^ (k + 1)) := by
  have hz' : z ≠ 0 := fun h ↦ hz (by simp [h])
  rw [resolventTransform_add_sum_eq h₂ hz, inv_pow, mul_inv_cancel_left₀ (pow_ne_zero _ hz')]
  rw [resolventTransform_apply,
    TauCeti.MeasureTheory.integral_withDensity_ofReal (by fun_prop)
      (ae_of_all _ fun x ↦ sq_nonneg x)]
  simp [Complex.real_smul]

private theorem tendsto_resolventTransform_withDensity_sq
    (h₂ : Integrable (fun x : ℝ ↦ x ^ 2) μ)
    (hm : ∀ k < 2, ∫ x, x ^ k ∂μ = s k) (n : ℕ)
    (h : Tendsto (fun y : ℝ ↦ (y * I) ^ (2 + n + 1) *
      (resolventTransform μ (y * I) + ∑ k ∈ range (2 + n), (s k : ℂ) * (y * I)⁻¹ ^ (k + 1)))
      atTop (𝓝 (-(s (2 + n) : ℂ)))) :
    Tendsto (fun y : ℝ ↦ (y * I) ^ (n + 1) *
      (resolventTransform (μ.withDensity fun x ↦ ENNReal.ofReal (x ^ 2)) (y * I) +
        ∑ k ∈ range n, (s (2 + k) : ℂ) * (y * I)⁻¹ ^ (k + 1)))
      atTop (𝓝 (-(s (2 + n) : ℂ))) := by
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with y hy
  have hz : (y * I : ℂ).im ≠ 0 := by simpa using hy
  have hz' : (y : ℂ) * I ≠ 0 := by simpa using hy
  rw [resolventTransform_withDensity_sq h₂ hz, sum_congr (s₁ := range 2) rfl
    (fun k hk ↦ congrArg (fun t : ℝ ↦ (t : ℂ) * (y * I)⁻¹ ^ (k + 1)) (hm k (mem_range.mp hk)))]
  -- Separate the two known coefficients, then cancel the square in each tail term.
  rw [sum_range_add, ← add_assoc, add_assoc 2 n, pow_add, mul_comm (_ ^ 2)]
  rw [mul_assoc, mul_add, mul_sum]
  congr 2
  refine sum_congr rfl fun k _ ↦ ?_
  rw [add_assoc, pow_add, mul_left_comm, inv_pow _ 2,
    mul_inv_cancel_left₀ (pow_ne_zero _ hz')]

/-- **Moment recovery.** If the resolvent transform of a finite measure has an expansion
to every order along the positive imaginary axis, the coefficients are its moments.
No integrability of powers is assumed. -/
theorem integrable_pow_and_integral_eq_of_tendsto_resolventTransform
    (hs : ∀ n : ℕ, Tendsto (fun y : ℝ ↦ (y * I) ^ (n + 1) *
      (resolventTransform μ (y * I) + ∑ k ∈ range n, (s k : ℂ) * (y * I)⁻¹ ^ (k + 1)))
      atTop (𝓝 (-(s n : ℂ)))) (n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ n) μ ∧ ∫ x, x ^ n ∂μ = s n := by
  -- Each induction step peels off the mass and first moment of the current measure.
  induction n using Nat.strong_induction_on generalizing μ s with
  | ind n ih =>
    have h₀ : μ.real Set.univ = s 0 := by
      have h := hs 0
      simp only [range_zero, sum_empty, add_zero, zero_add, pow_one] at h
      exact ofReal_injective (neg_injective (tendsto_nhds_unique
        tendsto_mul_I_mul_resolventTransform h))
    have hm₀ : ∫ x : ℝ, x ^ 0 ∂μ = s 0 := by simpa using h₀
    have h₂ := integrable_sq_of_tendsto_resolventTransform_add_sum h₀ (hs 2)
    have h₁ : Integrable (fun x : ℝ ↦ x ^ 1) μ := by
      apply (integrable_norm_iff (by fun_prop)).mp
      simpa using integrable_norm_pow_of_le (f := id) aestronglyMeasurable_id one_le_two
        (μ := μ) (by simpa [Real.norm_eq_abs] using h₂)
    have hm₁ : ∫ x : ℝ, x ^ 1 ∂μ = s 1 := by
      have h := tendsto_mul_I_pow_mul_resolventTransform_add_sum h₁
      simp only [sum_range_one, hm₀] at h
      exact ofReal_injective (neg_injective (tendsto_nhds_unique h (by
        simpa only [sum_range_one] using hs 1)))
    match n with
    | 0 => exact ⟨by simp, hm₀⟩
    | 1 => exact ⟨h₁, hm₁⟩
    | n + 2 =>
      have hm : ∀ k < 2, ∫ x, x ^ k ∂μ = s k := by
        intro k hk
        interval_cases k
        · exact hm₀
        · exact hm₁
      have := isFiniteMeasure_withDensity_ofReal h₂.2
      have hw := ih n (by omega) (s := fun k ↦ s (2 + k))
        (μ := μ.withDensity fun x ↦ ENNReal.ofReal (x ^ 2))
        (fun k ↦ tendsto_resolventTransform_withDensity_sq h₂ hm k (hs (2 + k)))
      have hp : 0 ≤ᵐ[μ] fun x : ℝ ↦ x ^ 2 := ae_of_all _ sq_nonneg
      rw [TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff (by fun_prop) hp,
        TauCeti.MeasureTheory.integral_withDensity_ofReal (by fun_prop) hp] at hw
      simpa only [Nat.add_comm n 2, pow_add, smul_eq_mul] using hw

/-- **Uniform moment expansion.** The scaled error tends to zero uniformly over measures
with the same moments through order `2 * (n + 1)`. In particular this holds on the full
solution set of a Hamburger moment problem, even when the solution is not unique. -/
theorem tendstoUniformlyOn_pow_mul_resolventTransform_add_sum
    (n : ℕ) {S : Set (Measure ℝ)}
    (hS : ∀ μ ∈ S, ∀ k ≤ 2 * (n + 1), Integrable (fun x : ℝ ↦ x ^ k) μ ∧ ∫ x, x ^ k ∂μ = s k) :
    TendstoUniformlyOn (fun (y : ℝ) (μ : Measure ℝ) ↦ (y : ℂ) ^ (n + 1) *
      (resolventTransform μ (y * I) + ∑ k ∈ range (n + 1), (s k : ℂ) * (y * I)⁻¹ ^ (k + 1)))
      (fun _ ↦ 0) atTop S := by
  let r := n + 1
  have ht : Tendsto (fun y : ℝ ↦ (s 0 + s (2 * r)) / y) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_
  filter_upwards [ht.eventually_lt_const hε, eventually_gt_atTop 0] with y hy hy₀
  intro ν hν
  obtain ⟨h₀, hm₀⟩ := hS ν hν 0 (Nat.zero_le _)
  have : IsFiniteMeasure ν := by simpa [integrable_const_iff] using h₀
  have hrle : r ≤ 2 * r := by omega
  have hr := (hS ν hν r hrle).1
  obtain ⟨h₂, hm₂⟩ := hS ν hν (2 * r) le_rfl
  have hbound : (∫ x, |x| ^ r ∂ν) ≤ s 0 + s (2 * r) := by
    rw [← hm₀, ← hm₂, ← integral_add h₀ h₂]
    refine integral_mono (by simpa only [abs_pow] using hr.abs) (h₀.add h₂) fun x ↦ ?_
    rw [pow_zero, mul_comm 2, pow_mul, ← abs_pow]
    nlinarith [sq_abs (x ^ r), sq_nonneg (|x ^ r| - 1)]
  have hz : (y * I : ℂ).im ≠ 0 := by simpa using hy₀.ne'
  have hb := norm_resolventTransform_add_sum_le hr hz
  rw [sum_congr (s₁ := range r) rfl (fun k hk ↦ congrArg
    (fun t : ℝ ↦ (t : ℂ) * (y * I)⁻¹ ^ (k + 1))
    (hS ν hν k ((mem_range.mp hk).le.trans hrle)).2)] at hb
  simp only [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hy₀, norm_I, mul_one,
    mul_I_im, ofReal_re] at hb
  rw [dist_zero_left, norm_mul, norm_pow, norm_real, Real.norm_eq_abs, abs_of_pos hy₀]
  refine lt_of_le_of_lt ((mul_le_mul_of_nonneg_left hb (pow_nonneg hy₀.le r)).trans ?_) hy
  field_simp
  exact hbound

end MeasureTheory
