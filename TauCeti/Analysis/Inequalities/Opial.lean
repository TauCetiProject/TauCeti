/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Reparam
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.Integral.MeanInequalities

/-!
# Opial's inequality

If `g` is absolutely continuous on `[0, a]` with `g 0 = 0`, then

`∫₀^a |g g'| ≤ (a / 2) ∫₀^a g'²`,

and if `f` is absolutely continuous on `[0, h]` with `f 0 = f h = 0`, then

`∫₀^h |f f'| ≤ (h / 4) ∫₀^h f'²`.

The integrals are lower Lebesgue integrals over `(0, a]` and `(0, h]`, so no integrability
hypothesis on `g'²` is needed; for `a ≤ 0` or `h ≤ 0` both sides vanish. The equality cases are not
treated here.

## Main results

* `TauCeti.opial_half`: Opial's inequality for a function vanishing at `0`.
* `TauCeti.opial`: Opial's inequality for a function vanishing at both endpoints.

## Proof route

Mallows' proof. With `H x = ∫₀ˣ |g'|`, `|g| ≤ H` on `[0, a]`
(`AbsolutelyContinuousOnInterval.norm_sub_le_integral_norm_deriv_sub`), so
`∫₀^a |g g'| ≤ ∫₀^a H |g'| = H(a)² / 2` (`IntervalIntegrable.integral_mul_pow_integral`), and
`H(a)² ≤ a ∫₀^a g'²` by the Cauchy–Schwarz inequality (`MeasureTheory.sq_lintegral_le`).
Opial's inequality applies the one-endpoint form on `[0, h / 2]` to `f` and to `y ↦ f (h - y)`,
which is absolutely continuous (`AbsolutelyContinuousOnInterval.comp_affine`); the reflection
`y ↦ h - y`, which preserves Lebesgue measure
(`MeasureTheory.Measure.measurePreserving_sub_left`), moves the second half of `(0, h]` onto
`(0, h / 2]`
(`MeasureTheory.MeasurePreserving.setLIntegral_comp_preimage_emb`).

## References

* D. S. Mitrinović, *Analytic Inequalities*, Grundlehren 165, Springer, Berlin, 1970, §2.23.2,
  Theorems 1, 2 and 2′, p. 154; Mallows' proof, p. 155.
-/

public section

open Set MeasureTheory Filter
open scoped ENNReal

namespace TauCeti

/-- Opial's one-endpoint inequality for `a > 0`. -/
private theorem opial_half_of_pos {g : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hg : AbsolutelyContinuousOnInterval g 0 a) (hg0 : g 0 = 0) :
    ∫⁻ x in Ioc 0 a, ‖g x * deriv g x‖ₑ ≤
      ENNReal.ofReal (a / 2) * ∫⁻ x in Ioc 0 a, ‖deriv g x‖ₑ ^ 2 := by
  have hint : IntervalIntegrable (fun t ↦ |deriv g t|) volume 0 a :=
    hg.intervalIntegrable_deriv.abs
  have hgH : ∀ x ∈ Icc 0 a, |g x| ≤ ∫ t in 0..x, |deriv g t| := fun x hx ↦ by
    have h := (hg.mono (uIcc_subset_uIcc left_mem_uIcc (by rw [uIcc_of_le ha.le]; exact hx))
      ).norm_sub_le_integral_norm_deriv_sub (γ := fun _ ↦ 0)
      (LipschitzWith.const (0 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval hg0
      ⟨hx.1, le_rfl⟩
    simpa only [Real.norm_eq_abs, deriv_const', sub_zero] using h
  have hHH : ∫ x in 0..a, (∫ t in 0..x, |deriv g t|) * |deriv g x| =
      (∫ t in 0..a, |deriv g t|) ^ 2 / 2 := by
    have h := hint.integral_mul_pow_integral 1
    norm_num only [pow_one] at h
    simp_rw [mul_comm _ |deriv g _|, h]
  have hHi : IntervalIntegrable (fun x ↦ (∫ t in 0..x, |deriv g t|) * |deriv g x|) volume 0 a :=
    hint.continuousOn_mul (hint.absolutelyContinuousOnInterval_intervalIntegral
      left_mem_uIcc).continuousOn
  -- `H(a) = ∫⁻ ‖g'‖` and Cauchy–Schwarz.
  have hHa : ENNReal.ofReal (∫ t in 0..a, |deriv g t|) = ∫⁻ x in Ioc 0 a, ‖deriv g x‖ₑ := by
    rw [intervalIntegral.integral_of_le ha.le, ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le).1 hint)
      (Eventually.of_forall fun x ↦ abs_nonneg _)]
    simp only [Real.eNorm_eq_ofReal_abs]
  have hcs : (∫⁻ x in Ioc 0 a, ‖deriv g x‖ₑ) ^ 2 ≤
      (∫⁻ _ in Ioc 0 a, (1 : ℝ≥0∞)) * ∫⁻ x in Ioc 0 a, ‖deriv g x‖ₑ ^ 2 :=
    sq_lintegral_le aemeasurable_const
      (((intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le).1
        hg.intervalIntegrable_deriv).aemeasurable.eNorm.pow_const 2)
      (Eventually.of_forall fun x ↦ by rw [one_mul])
  rw [setLIntegral_const, Real.volume_Ioc, sub_zero, one_mul] at hcs
  calc ∫⁻ x in Ioc 0 a, ‖g x * deriv g x‖ₑ
      ≤ ∫⁻ x in Ioc 0 a, ENNReal.ofReal ((∫ t in 0..x, |deriv g t|) * |deriv g x|) := by
        refine setLIntegral_mono' measurableSet_Ioc fun x hx ↦ ?_
        rw [Real.eNorm_eq_ofReal_abs, abs_mul]
        exact ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (hgH x (Ioc_subset_Icc_self hx)) (abs_nonneg _))
    _ = ENNReal.ofReal ((∫ t in 0..a, |deriv g t|) ^ 2 / 2) := by
        rw [← hHH, intervalIntegral.integral_of_le ha.le, ofReal_integral_eq_lintegral_ofReal
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le).1 hHi)]
        refine (ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦ ?_
        exact mul_nonneg (intervalIntegral.integral_nonneg hx.1.le fun t _ ↦ abs_nonneg _)
          (abs_nonneg _)
    _ = ENNReal.ofReal (1 / 2) * (∫⁻ x in Ioc 0 a, ‖deriv g x‖ₑ) ^ 2 := by
        rw [← hHa, ← ENNReal.ofReal_pow (intervalIntegral.integral_nonneg ha.le fun t _ ↦
          abs_nonneg _), ← ENNReal.ofReal_mul (by norm_num)]
        ring_nf
    _ ≤ ENNReal.ofReal (1 / 2) * (ENNReal.ofReal a * ∫⁻ x in Ioc 0 a, ‖deriv g x‖ₑ ^ 2) := by
        gcongr
    _ = ENNReal.ofReal (a / 2) * ∫⁻ x in Ioc 0 a, ‖deriv g x‖ₑ ^ 2 := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
        ring_nf

/-- **Opial's inequality with one endpoint.** If `g` is absolutely continuous on `[0, a]` and
`g 0 = 0`, then `∫₀^a |g g'| ≤ (a / 2) ∫₀^a g'²`, the integrals being lower integrals over
`(0, a]`. -/
theorem opial_half {g : ℝ → ℝ} {a : ℝ} (hg : AbsolutelyContinuousOnInterval g 0 a)
    (hg0 : g 0 = 0) :
    ∫⁻ x in Ioc 0 a, ‖g x * deriv g x‖ₑ ≤
      ENNReal.ofReal (a / 2) * ∫⁻ x in Ioc 0 a, ‖deriv g x‖ₑ ^ 2 := by
  rcases le_or_gt a 0 with ha | ha
  · simp [Ioc_eq_empty (not_lt.2 ha)]
  exact opial_half_of_pos ha hg hg0

/-- **Opial's inequality.** If `f` is absolutely continuous on `[0, h]` and `f 0 = f h = 0`, then
`∫₀^h |f f'| ≤ (h / 4) ∫₀^h f'²`, the integrals being lower integrals over `(0, h]`. -/
theorem opial {f : ℝ → ℝ} {h : ℝ} (hf : AbsolutelyContinuousOnInterval f 0 h)
    (hf0 : f 0 = 0) (hfh : f h = 0) :
    ∫⁻ x in Ioc 0 h, ‖f x * deriv f x‖ₑ ≤
      ENNReal.ofReal (h / 4) * ∫⁻ x in Ioc 0 h, ‖deriv f x‖ₑ ^ 2 := by
  rcases le_or_gt h 0 with hh | hh
  · simp [Ioc_eq_empty (not_lt.2 hh)]
  have hh2 : 0 < h / 2 := by positivity
  have hsplit : Ioc 0 h = Ioc 0 (h / 2) ∪ Ioc (h / 2) h :=
    (Ioc_union_Ioc_eq_Ioc hh2.le (by linarith)).symm
  have hdisj : Disjoint (Ioc 0 (h / 2)) (Ioc (h / 2) h) := Ioc_disjoint_Ioc_of_le le_rfl
  have hquarter : h / 2 / 2 = h / 4 := by ring
  -- The left half.
  have hleft := opial_half (hf.mono (uIcc_subset_uIcc left_mem_uIcc
    (by rw [uIcc_of_le hh.le]; exact ⟨hh2.le, by linarith⟩))) hf0
  -- The right half, through the reflection `g y = f (h - y)`.
  have hg : AbsolutelyContinuousOnInterval (fun y ↦ f (h - y)) 0 (h / 2) := by
    have := hf.comp_affine (-1) h (a := 0) (b := h / 2) fun y hy ↦ by
      rw [uIcc_of_le hh2.le] at hy
      rw [uIcc_of_le hh.le]
      exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
    simpa [Function.comp_def, neg_one_mul, neg_add_eq_sub] using this
  have hright := opial_half hg (by simpa using hfh)
  simp only [deriv_comp_const_sub, mul_neg, eNorm_neg] at hright
  -- Reflect `(0, h / 2]` onto `[h / 2, h)`, which differs from `(h / 2, h]` by a null set.
  have hST : (fun y ↦ h - y) ⁻¹' Ico (h / 2) h = Ioc 0 (h / 2) := by
    ext y
    simp only [mem_preimage, mem_Ico, mem_Ioc]
    constructor <;> intro hy <;> constructor <;> linarith [hy.1, hy.2]
  have hpres := Measure.measurePreserving_sub_left (volume : Measure ℝ) h
  have hemb := (MeasurableEquiv.subLeft h).measurableEmbedding
  have hrefl := hpres.setLIntegral_comp_preimage_emb hemb (fun x ↦ ‖f x * deriv f x‖ₑ)
    (Ico (h / 2) h)
  have hrefl' := hpres.setLIntegral_comp_preimage_emb hemb (fun x ↦ ‖deriv f x‖ₑ ^ 2)
    (Ico (h / 2) h)
  rw [hST, setLIntegral_congr Ico_ae_eq_Ioc] at hrefl hrefl'
  rw [hrefl, hrefl'] at hright
  rw [hquarter] at hleft hright
  rw [hsplit, lintegral_union measurableSet_Ioc hdisj, lintegral_union measurableSet_Ioc hdisj,
    mul_add]
  exact add_le_add hleft hright

end TauCeti
