/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Layercake
import TauCeti.MeasureTheory.Integral.LayerCake
import TauCeti.MeasureTheory.Measure.Continuity

/-!
# Moments from a quadratic tail bound

Let `A` and `Y` be functions with values in `ℝ≥0∞` on a probability space, and let `θ` be a
positive finite scale. Suppose that the event `θ v < A` with `Y ≤ v` has probability at most
`P(A > v) ^ 2` for every `v > 0`, as in the Hoffmann-Jørgensen inequality. Above the level
`t₀ = inf {t > 0 | P(A > t) ≤ (2 θ ^ p)⁻¹}` the factor `P(A > v)` is at most `(2 θ ^ p)⁻¹`
(`MeasureTheory.Measure.measure_setOf_lt_le_of_isGLB`), so the good-λ inequality
`TauCeti.lintegral_rpow_le_of_goodLambda` applies to `A` with the majorant `max Y t₀`. When
`E Y ^ p < ∞` forces `E A ^ p < ∞`, this gives `E A ^ p ≤ 2 θ ^ p E Y ^ p + 2 (θ t₀) ^ p`.

## Main results

* `TauCeti.lintegral_rpow_le_of_quadratic_tail`: the moment bound from a quadratic tail bound.

## References

* M. Ledoux and M. Talagrand, *Probability in Banach Spaces*, Ergebnisse der Mathematik 23,
  Springer, 1991, proof of Proposition 6.8, p. 156.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- **Moments from a quadratic tail bound.** Let `A` and `Y` be almost everywhere measurable
functions with values in `ℝ≥0∞` on a probability space, let `p ≥ 0` and let `θ` be positive and
finite. If `P(θ v < A, Y ≤ v) ≤ P(v < A) ^ 2` for every `v > 0`, and `E Y ^ p < ∞` implies
`E A ^ p < ∞`, then `E A ^ p ≤ 2 θ ^ p E Y ^ p + 2 (θ t₀) ^ p` for
`t₀ = inf {t > 0 | P(t < A) ≤ (2 θ ^ p)⁻¹}` in `ℝ≥0∞`. -/
theorem lintegral_rpow_le_of_quadratic_tail [IsProbabilityMeasure μ]
    {A Y : Ω → ℝ≥0∞} (hA : AEMeasurable A μ) (hY : AEMeasurable Y μ) {p : ℝ} (hp : 0 ≤ p)
    {θ : ℝ≥0∞} (hθ₀ : θ ≠ 0) (hθ : θ ≠ ∞)
    (htail : ∀ v : ℝ≥0, 0 < v → μ {ω | θ * (v : ℝ≥0∞) < A ω ∧ Y ω ≤ v} ≤
      μ {ω | (v : ℝ≥0∞) < A ω} ^ 2)
    (hfin : ∫⁻ ω, Y ω ^ p ∂μ ≠ ∞ → ∫⁻ ω, A ω ^ p ∂μ ≠ ∞) :
    ∫⁻ ω, A ω ^ p ∂μ ≤ 2 * θ ^ p * ∫⁻ ω, Y ω ^ p ∂μ +
      2 * (θ * sInf {t : ℝ≥0∞ | 0 < t ∧ μ {ω | t < A ω} ≤ (2 * θ ^ p)⁻¹}) ^ p := by
  let S := {t : ℝ≥0∞ | 0 < t ∧ μ {ω | t < A ω} ≤ (2 * θ ^ p)⁻¹}
  set t₀ := sInf S
  set c : ℝ≥0∞ := θ ^ p
  have hc0 : c ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 hθ₀) hθ).ne'
  have hct : c ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hp hθ
  rcases eq_or_ne (∫⁻ ω, Y ω ^ p ∂μ) ∞ with hy | hy
  · simp [hy, hc0]
  have hgood (v : ℝ≥0) (hv₀ : 0 < v) :
      μ {ω | θ * (v : ℝ≥0∞) < A ω ∧ max (Y ω) t₀ ≤ 1 * (v : ℝ≥0∞)} ≤
        (2 * c)⁻¹ * μ {ω | (v : ℝ≥0∞) < A ω} := by
    rw [one_mul]
    by_cases hv : t₀ ≤ v
    · refine (measure_mono ?_).trans ((htail v hv₀).trans ?_)
      · exact fun ω hω ↦ ⟨hω.1, (max_le_iff.1 hω.2).1⟩
      rw [sq]
      have h₀ : μ {ω | t₀ < A ω} ≤ (2 * c)⁻¹ :=
        μ.measure_setOf_lt_le_of_isGLB (S := S) (fun _ h ↦ h.2) (isGLB_sInf S)
      exact mul_le_mul_left ((measure_mono fun ω hω ↦ hv.trans_lt hω).trans h₀) _
    · simp [max_le_iff, hv]
  have hδc : (2 * c)⁻¹ * c = 2⁻¹ := by
    rw [ENNReal.mul_inv (.inl two_ne_zero) (.inl ENNReal.ofNat_ne_top), mul_assoc,
      ENNReal.inv_mul_cancel hc0 hct, mul_one]
  have hhalf : (1 - (2 : ℝ≥0∞)⁻¹)⁻¹ = 2 := by
    rw [← one_div (2 : ℝ≥0∞), ENNReal.sub_half ENNReal.one_ne_top, one_div, inv_inv]
  have key := lintegral_rpow_le_of_goodLambda hA (hY.max (aemeasurable_const (b := t₀)))
    hp hθ₀ hθ hgood (by rw [hδc]; exact ENNReal.inv_lt_one.2 ENNReal.one_lt_two) (hfin hy)
  rw [hδc, hhalf, div_one] at key
  have hB : ∫⁻ ω, (max (Y ω) t₀) ^ p ∂μ ≤ ∫⁻ ω, Y ω ^ p ∂μ + t₀ ^ p := by
    rw [← mul_one (t₀ ^ p), ← measure_univ (μ := μ), ← lintegral_const,
      ← lintegral_add_right _ measurable_const]
    refine lintegral_mono fun ω ↦ ?_
    rw [ENNReal.max_rpow hp]
    apply max_le_add_of_nonneg <;> simp
  refine key.trans ((mul_le_mul_right hB _).trans_eq ?_)
  rw [mul_add, ENNReal.mul_rpow_of_nonneg _ _ hp, mul_assoc 2 (θ ^ p) (t₀ ^ p)]

end TauCeti
