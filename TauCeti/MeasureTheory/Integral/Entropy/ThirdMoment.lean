/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Moments.Variance
public import TauCeti.MeasureTheory.Integral.Entropy.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.Analysis.SpecialFunctions.Log.Bounds
import TauCeti.Probability.Moments.AbsThird

/-!
# Entropy of a square bounded by a third moment

Let `v ≥ 0` have a finite third moment under a probability measure `μ`, with mean `a` and
variance `S`, and put `λ² = ∫ v² = a² + S`. The cubic majorant of `t² log t²`
(`Real.sq_mul_log_sq_sub_le`), rescaled by `λ` and integrated, bounds `Ent (v²)` by `2 / (3 λ)`
times `∫ (v - λ)² (v + 2 λ) = 2 λ³ - 2 a³ + ∫ (v - a)³`, where the last step is the expansion
of the third moment about the mean. So any bound `|∫ (v - a)³| ≤ 3 S Q` on the third central
moment gives `Ent (v²) ≤ 2 (S + Q²)`. The final step is the polynomial identity
`4 λ (6 λ Q² - 6 S Q + 6 λ S - 4 λ³ + 4 a³) = 6 (2 λ Q - S)² + 2 (λ - a)³ (λ + 3 a)` for
`S = λ² - a²`, together with `0 ≤ a ≤ λ`.

The hypothesis `v ≥ 0` enters twice: in the pointwise inequality `Real.sq_mul_log_sq_sub_le`,
which requires a nonnegative argument, and through `0 ≤ a` in the polynomial inequality.

For a trigonometric polynomial on the circle, `S² Q` with `Q² = ∑ (|n| - 1) ‖cₙ‖²` bounds the
third central moment, and this criterion gives Weissler's logarithmic Sobolev inequality
(`TauCeti.entropy_sq_le_two_mul_sum_abs_mul_norm_sq`).

## Main results

* `MeasureTheory.Measure.entropy_sq_le_of_abs_integral_pow_three_le`: if
  `|∫ (v - ∫ v)³| ≤ 3 Var[v] Q`, then `Ent (v²) ≤ 2 (Var[v] + Q²)`.

## References

* X. Xie and H. Zhang, *Sharp log-Sobolev inequalities on finite cyclic groups*,
  arXiv:2606.02847 (2026), Section 5: the reduction of the entropy to a third-moment bound.
-/

public section

open MeasureTheory ProbabilityTheory Real

namespace MeasureTheory.Measure

/-- The final polynomial inequality: with `S = λ² - a²`, `0 ≤ a ≤ λ` and `m ≤ 3 S Q`, the cubic
bound `2 / (3 λ) (2 λ³ - 2 a³ + m)` is at most `2 (S + Q²)`. -/
private theorem two_div_mul_le {l a S Q m : ℝ} (hl : 0 < l) (ha : 0 ≤ a) (hal : a ≤ l)
    (hS : S = l ^ 2 - a ^ 2) (hm : m ≤ 3 * S * Q) :
    2 / (3 * l) * (2 * l ^ 3 - 2 * a ^ 3 + m) ≤ 2 * (S + Q ^ 2) := by
  have key : 4 * l * (6 * l * Q ^ 2 - 6 * S * Q + 6 * l * S - 4 * l ^ 3 + 4 * a ^ 3) =
      6 * (2 * l * Q - S) ^ 2 + 2 * ((l - a) ^ 3 * (l + 3 * a)) := by
    subst hS
    ring
  have hX : 0 ≤ 6 * l * Q ^ 2 - 6 * S * Q + 6 * l * S - 4 * l ^ 3 + 4 * a ^ 3 := by
    have h : 0 ≤ 4 * l * (6 * l * Q ^ 2 - 6 * S * Q + 6 * l * S - 4 * l ^ 3 + 4 * a ^ 3) := by
      rw [key]
      have : 0 ≤ l - a := by linarith
      positivity
    exact (mul_nonneg_iff_of_pos_left (by positivity)).1 h
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The cubic `(v - λ)² (v + 2 λ) = v³ - 3 λ² v + 2 λ³` is integrable when `v` and `v³` are. -/
private theorem integrable_sub_sq_mul_add {μ : Measure Ω} [IsFiniteMeasure μ] {v : Ω → ℝ}
    (hI1 : Integrable v μ) (hI3 : Integrable (fun x ↦ v x ^ 3) μ) (l : ℝ) :
    Integrable (fun x ↦ (v x - l) ^ 2 * (v x + 2 * l)) μ := by
  have hq : Integrable (fun x ↦ v x ^ 3 - 3 * l ^ 2 * v x + 2 * l ^ 3) μ :=
    (hI3.sub (hI1.const_mul _)).add (integrable_const _)
  exact hq.congr (.of_forall fun x ↦ by ring)

/-- The rescaled cubic majorant of `t² log t²` is integrable for `v` with integrable `v`, `v²`
and `v³`. -/
private theorem integrable_rescaled_cubic {μ : Measure Ω} [IsFiniteMeasure μ] {v : Ω → ℝ}
    (hI1 : Integrable v μ) (hI2 : Integrable (fun x ↦ v x ^ 2) μ)
    (hI3 : Integrable (fun x ↦ v x ^ 3) μ) (l : ℝ) :
    Integrable (fun x ↦ 2 / (3 * l) * ((v x - l) ^ 2 * (v x + 2 * l)) + (v x ^ 2 - l ^ 2)) μ :=
  ((integrable_sub_sq_mul_add hI1 hI3 l).const_mul _).add (hI2.sub (integrable_const _))

/-- The integral of the rescaled cubic majorant of `t² log t²`, in terms of the first three
moments: `2 / (3 λ) (∫ v³ - 3 λ² ∫ v + 2 λ³) + (∫ v² - λ²)`. -/
private theorem integral_rescaled_cubic {μ : Measure Ω} [IsProbabilityMeasure μ] {v : Ω → ℝ}
    (hI1 : Integrable v μ) (hI2 : Integrable (fun x ↦ v x ^ 2) μ)
    (hI3 : Integrable (fun x ↦ v x ^ 3) μ) (l : ℝ) :
    ∫ x, (2 / (3 * l) * ((v x - l) ^ 2 * (v x + 2 * l)) + (v x ^ 2 - l ^ 2)) ∂μ =
      2 / (3 * l) * (∫ x, v x ^ 3 ∂μ - 3 * l ^ 2 * ∫ x, v x ∂μ + 2 * l ^ 3) +
        (∫ x, v x ^ 2 ∂μ - l ^ 2) := by
  have hlin : Integrable (fun x ↦ v x ^ 3 - 3 * l ^ 2 * v x) μ := hI3.sub (hI1.const_mul _)
  -- The cubic integrates to `∫ v³ - 3 λ² ∫ v + 2 λ³`.
  have hcub : ∫ x, (v x - l) ^ 2 * (v x + 2 * l) ∂μ =
      ∫ x, v x ^ 3 ∂μ - 3 * l ^ 2 * ∫ x, v x ∂μ + 2 * l ^ 3 := by
    have hexp : ∫ x, (v x ^ 3 - 3 * l ^ 2 * v x + 2 * l ^ 3) ∂μ =
        ∫ x, v x ^ 3 ∂μ - 3 * l ^ 2 * ∫ x, v x ∂μ + 2 * l ^ 3 := by
      rw [integral_add hlin (integrable_const _), integral_sub hI3 (hI1.const_mul _),
        integral_const_mul, integral_const, probReal_univ, one_smul]
    rw [← hexp]
    exact integral_congr_ae (.of_forall fun x ↦ by ring)
  have hsub : Integrable (fun x ↦ v x ^ 2 - l ^ 2) μ := hI2.sub (integrable_const _)
  rw [integral_add ((integrable_sub_sq_mul_add hI1 hI3 l).const_mul _) hsub, integral_const_mul,
    hcub,
    integral_sub hI2 (integrable_const _), integral_const, probReal_univ, one_smul]

/-- **Reduction of the entropy of a square to a third-moment bound.** Let `v ≥ 0` have a finite
third moment under a probability measure. If `|∫ (v - ∫ v)³| ≤ 3 Var[v] Q`, then
`Ent (v²) ≤ 2 (Var[v] + Q²)`. -/
theorem entropy_sq_le_of_abs_integral_pow_three_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    {v : Ω → ℝ} (hv : MemLp v 3 μ) (hv0 : 0 ≤ᵐ[μ] v) {Q : ℝ}
    (hm : |∫ x, (v x - ∫ y, v y ∂μ) ^ 3 ∂μ| ≤ 3 * Var[v; μ] * Q) :
    μ.entropy (fun x ↦ v x ^ 2) ≤ 2 * (Var[v; μ] + Q ^ 2) := by
  set a := ∫ x, v x ∂μ
  set S := Var[v; μ]
  set m := ∫ x, (v x - a) ^ 3 ∂μ
  have h2 : MemLp v 2 μ := hv.mono_exponent (by norm_num)
  have hI1 : Integrable v μ := hv.integrable (by norm_num)
  have hI2 : Integrable (fun x ↦ v x ^ 2) μ := h2.integrable_sq
  have hI3 : Integrable (fun x ↦ v x ^ 3) μ := (hv.integrable_norm_pow' (p := 3)).mono'
    (hv.aestronglyMeasurable.pow 3) (.of_forall fun x ↦ by rw [norm_pow])
  -- The entropy integrand grows at most cubically, so it is integrable.
  have hlog : Integrable (fun x ↦ v x ^ 2 * log (v x ^ 2)) μ :=
    ((integrable_const (1 : ℝ)).add (hv.integrable_norm_pow' (p := 3))).mono'
      (continuous_mul_log.comp_aestronglyMeasurable (hv.aestronglyMeasurable.pow 2))
      (.of_forall fun x ↦ by
        simpa only [Pi.add_apply, norm_eq_abs] using abs_sq_mul_log_sq_le (v x))
  have hN : ∫ x, v x ^ 2 ∂μ = a ^ 2 + S := by
    linear_combination (variance_eq_sub h2).symm
  have hM3 : ∫ x, v x ^ 3 ∂μ = m + 3 * a * S + a ^ 3 :=
    hv.integral_pow_three_eq_integral_sub_pow_three_add
  have ha0 : 0 ≤ a := integral_nonneg_of_ae hv0
  have hS : 0 ≤ S := variance_nonneg v μ
  rw [entropy_def, hN]
  rcases (add_nonneg (sq_nonneg a) hS).eq_or_lt with h0 | hpos
  · -- If `∫ v² = 0`, then `v² = 0` almost everywhere and the entropy vanishes.
    have hae : (fun x ↦ v x ^ 2) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg (v x)) hI2).1 (hN.trans h0.symm)
    have h1 := (entropy_congr_ae μ hae).trans (entropy_zero μ)
    rw [entropy_def, hN, ← h0, zero_mul, sub_zero] at h1
    rw [← h0, zero_mul, sub_zero, h1]
    positivity
  set l := √(a ^ 2 + S)
  have hl : 0 < l := sqrt_pos.2 hpos
  have hl2 : l ^ 2 = a ^ 2 + S := sq_sqrt hpos.le
  have hal : a ≤ l := by nlinarith
  -- Integrate the rescaled pointwise inequality; its left side is the entropy.
  have hf : Integrable (fun x ↦ v x ^ 2 * log (v x ^ 2) - v x ^ 2 * log (l ^ 2)) μ :=
    hlog.sub (hI2.mul_const _)
  have hint := integral_mono_ae hf (integrable_rescaled_cubic hI1 hI2 hI3 l)
    (hv0.mono fun x hx ↦ sq_mul_log_sq_sub_le hx hl)
  have hL : ∫ x, (v x ^ 2 * log (v x ^ 2) - v x ^ 2 * log (l ^ 2)) ∂μ =
      ∫ x, v x ^ 2 * log (v x ^ 2) ∂μ - (a ^ 2 + S) * log (a ^ 2 + S) := by
    rw [integral_sub hlog (hI2.mul_const _), integral_mul_const, hN, hl2]
  rw [hL, integral_rescaled_cubic hI1 hI2 hI3 l, hM3, hN, hl2] at hint
  refine hint.trans (le_of_eq_of_le ?_ (two_div_mul_le hl ha0 hal (S := S) (Q := Q) (m := m)
    (by linarith) ((le_abs_self m).trans hm)))
  rw [show S = l ^ 2 - a ^ 2 by linarith]
  field_simp
  ring

end MeasureTheory.Measure
