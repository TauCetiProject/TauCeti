/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Hankel.RepresentingMeasure
public import TauCeti.MeasureTheory.Measure.ResolventTransform.Expansion
import TauCeti.MeasureTheory.Function.PolynomialMemLp
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity

/-!
# Moment recovery and uniform expansions of the resolvent transform

For a finite measure on the real line, an asymptotic expansion of the resolvent transform
through even order on the positive imaginary axis identifies the moments up to that order
with the coefficients. This is the moment recovery step of the Hamburger–Nevanlinna theorem.

The key operation is to replace the measure by `x² dμ`. The second-order remainder controls
its mass, and its transform has the original expansion with the first two coefficients removed.

## Main statements

* `MeasureTheory.representsUpTo_of_tendsto_resolventTransform` recovers the moments
  through order `2 * m` from the corresponding finite expansion.
* `MeasureTheory.tendstoUniformlyOn_pow_mul_resolventTransform_add_sum` gives the converse
  expansion through order `n` uniformly over measures sharing moments through even order
  `2 * m ≥ n + 1`.

## References

* K. Schmüdgen, *The Moment Problem*, Proposition 7.12, pp. 153–155.
-/

public section

open Complex Filter Finset
open scoped Topology

variable {s : ℕ → ℝ}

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
      simp only [sum_range_succ, sum_range_zero, zero_add, inv_pow]
      field_simp
      ring
    rw [he _ _ hz, h₀]
    simp only [pow_succ, pow_zero, one_mul, add_re, mul_re, mul_im, ofReal_re, ofReal_im,
      I_re, I_im]
    ring
  exact integrable_sq_of_eventually_mul_sub_mul_im_resolventTransform_le
    (ht.eventually_le_const (lt_add_one _))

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
  rw [resolventTransform_withDensity_pow (ae_of_all _ sq_nonneg) h₂ hz,
    sum_congr (s₁ := range 2) rfl
    (fun k hk ↦ congrArg (fun t : ℝ ↦ (t : ℂ) * (y * I)⁻¹ ^ (k + 1)) (hm k (mem_range.mp hk)))]
  -- Separate the two known coefficients, then cancel the square in each tail term.
  have tail : ((y : ℂ) * I) ^ 2 *
      (∑ k ∈ range n, (s (2 + k) : ℂ) * (y * I)⁻¹ ^ (2 + k + 1)) =
      ∑ k ∈ range n, (s (2 + k) : ℂ) * (y * I)⁻¹ ^ (k + 1) := by
    rw [mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [add_assoc, pow_add]
    field_simp
  rw [sum_range_add, ← tail, add_assoc 2 n, pow_add]
  ring

/-- **Moment recovery.** If the resolvent transform of a finite measure has an expansion
through order `2 * m` along the positive imaginary axis, its coefficients are the moments
through that order.
No integrability of powers is assumed. -/
theorem representsUpTo_of_tendsto_resolventTransform {m : ℕ}
    (hs : ∀ n ≤ 2 * m, Tendsto (fun y : ℝ ↦ (y * I) ^ (n + 1) *
      (resolventTransform μ (y * I) + ∑ k ∈ range n, (s k : ℂ) * (y * I)⁻¹ ^ (k + 1)))
      atTop (𝓝 (-(s n : ℂ)))) :
    TauCeti.RepresentsUpTo μ s (2 * m) := by
  apply TauCeti.representsUpTo_iff.mpr
  intro n hn
  -- Each induction step peels off the mass and first moment of the current measure.
  induction n using Nat.strong_induction_on generalizing μ s m with
  | ind n ih =>
    have h₀ : μ.real Set.univ = s 0 := by
      have h := hs 0 (Nat.zero_le _)
      simp only [range_zero, sum_empty, add_zero, zero_add, pow_one] at h
      exact ofReal_injective (neg_injective (tendsto_nhds_unique
        tendsto_mul_I_mul_resolventTransform h))
    have hm₀ : ∫ x : ℝ, x ^ 0 ∂μ = s 0 := by simpa using h₀
    obtain _ | m := m
    · obtain rfl : n = 0 := by omega
      exact ⟨by simp, hm₀⟩
    have h₂ := integrable_sq_of_tendsto_resolventTransform_add_sum h₀ (hs 2 (by omega))
    have h₁ := TauCeti.integrable_pow_of_integrable_pow_two_mul (k := 1) (n := 1)
      (by omega) (by simpa only [mul_one] using h₂)
    have hm₁ : ∫ x : ℝ, x ^ 1 ∂μ = s 1 := by
      have h := tendsto_mul_I_pow_mul_resolventTransform_add_sum h₁
      simp only [sum_range_one, hm₀] at h
      exact ofReal_injective (neg_injective (tendsto_nhds_unique h (by
        simpa only [sum_range_one] using hs 1 (by omega))))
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
        (fun k (hk : k ≤ 2 * m) ↦
          tendsto_resolventTransform_withDensity_sq h₂ hm k (hs (2 + k) (by omega)))
        (by omega)
      have hp : 0 ≤ᵐ[μ] fun x : ℝ ↦ x ^ 2 := ae_of_all _ sq_nonneg
      rw [TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff (by fun_prop) hp,
        TauCeti.MeasureTheory.integral_withDensity_ofReal (by fun_prop) hp] at hw
      simpa only [Nat.add_comm n 2, pow_add, smul_eq_mul] using hw

/-- **Uniform moment expansion.** On the positive imaginary axis the resolvent remainder
`y^(n+1) (m_μ(iy) + ∑_{k ≤ n} sₖ (iy)^{-(k+1)})` tends to zero as `y → ∞`, uniformly over
measures with moments `sₖ` through an even order `2 * m ≥ n + 1`. This includes the full
solution set of a Hamburger moment problem, even when the solution is not unique. -/
theorem tendstoUniformlyOn_pow_mul_resolventTransform_add_sum
    (n : ℕ) {m : ℕ} (hn : n + 1 ≤ 2 * m) {S : Set (Measure ℝ)}
    (hS : ∀ μ ∈ S, TauCeti.RepresentsUpTo μ s (2 * m)) :
    TendstoUniformlyOn (fun (y : ℝ) (μ : Measure ℝ) ↦ (y : ℂ) ^ (n + 1) *
      (resolventTransform μ (y * I) + ∑ k ∈ range (n + 1), (s k : ℂ) * (y * I)⁻¹ ^ (k + 1)))
      (fun _ ↦ 0) atTop S := by
  apply tendstoUniformlyOn_pow_mul_resolventTransform_add_sum_of_integral_le n
    (C := s 0 + s (2 * m))
  intro ν hν
  have h := hS ν hν
  have hr := h.integrable_pow hn
  refine ⟨h.isFiniteMeasure, fun k hk ↦ h.integral_pow (by omega), hr, ?_⟩
  have h₀ := h.integrable_pow (Nat.zero_le _)
  have h₂ := h.integrable_pow le_rfl
  rw [← h.integral_pow (Nat.zero_le _), ← h.integral_pow le_rfl, ← integral_add h₀ h₂]
  refine integral_mono (by simpa only [abs_pow] using hr.abs) (h₀.add h₂) fun x ↦ ?_
  rw [pow_zero, ← (even_two_mul m).pow_abs]
  rcases le_total |x| 1 with hx | hx
  · exact (pow_le_one₀ (abs_nonneg x) hx).trans (le_add_of_nonneg_right (by positivity))
  · exact (pow_le_pow_right₀ hx hn).trans (le_add_of_nonneg_left zero_le_one)

end MeasureTheory
