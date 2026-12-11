/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# The reverse Minkowski inequality

For an exponent `0 < p ≤ 1` and arbitrary functions `f g : α → ℝ≥0∞` on a measure space,

`(∫⁻ f ^ p) ^ (1/p) + (∫⁻ g ^ p) ^ (1/p) ≤ (∫⁻ (f + g) ^ p) ^ (1/p)`.

For `p < 1` this reverses Minkowski's inequality; for `p = 1` it is superadditivity of the lower
Lebesgue integral. Nonnegativity of the values is essential: for signed functions only the
quasi-triangle inequality `ENNReal.lintegral_Lp_add_le_of_le_one` holds. The statement is in
`ℝ≥0∞`, so it needs neither measurability nor integrability hypotheses; for `p > 1` it fails
(indicators of two disjoint sets of measure `1` give `2 ≤ 2 ^ (1/p)`).

The proof applies Hölder's inequality with the weights `p` and `1 - p` to `f (f + g) ^ (p - 1)`
and `(f + g) ^ p`, which gives the reverse Hölder inequality
`∫⁻ f ^ p ≤ (∫⁻ f (f + g) ^ (p - 1)) ^ p (∫⁻ (f + g) ^ p) ^ (1 - p)`, and the same for `g`; the
two integrals `∫⁻ f (f + g) ^ (p - 1)` and `∫⁻ g (f + g) ^ (p - 1)` add up to `∫⁻ (f + g) ^ p`.
Non-measurable functions are reduced to measurable minorants with the same integrals.

## Main results

* `TauCeti.lintegral_rpow_add_rpow_le`: the reverse Minkowski inequality.
* `MeasureTheory.exists_measurable_le_lintegral_rpow_eq`: every `f : α → ℝ≥0∞` has a measurable
  minorant `g ≤ f` with `∫⁻ g ^ p = ∫⁻ f ^ p`, for `p ≥ 0`.

## References

* G. H. Hardy, J. E. Littlewood and G. Pólya, *Inequalities*, 2nd ed., Cambridge University
  Press, 1952, Theorem 198, (6.13.2), p. 146, and Theorem 24, (2.11.2), p. 30.
-/

public section

open MeasureTheory
open scoped ENNReal

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ}

/-- Every function `f : α → ℝ≥0∞` has a measurable minorant `g ≤ f` with the same integral
`∫⁻ g ^ p = ∫⁻ f ^ p`, for every exponent `p ≥ 0`. -/
theorem MeasureTheory.exists_measurable_le_lintegral_rpow_eq (f : α → ℝ≥0∞) (hp : 0 ≤ p) :
    ∃ g : α → ℝ≥0∞, Measurable g ∧ g ≤ f ∧ ∫⁻ a, f a ^ p ∂μ = ∫⁻ a, g a ^ p ∂μ := by
  rcases hp.eq_or_lt with rfl | hp
  · exact ⟨0, measurable_zero, zero_le, by simp only [ENNReal.rpow_zero]⟩
  obtain ⟨u, hu, hu_le, hu_eq⟩ := exists_measurable_le_lintegral_eq μ fun a ↦ f a ^ p
  refine ⟨fun a ↦ u a ^ (1 / p), hu.pow_const _, fun a ↦ ?_, ?_⟩
  · calc u a ^ (1 / p) ≤ (f a ^ p) ^ (1 / p) := ENNReal.rpow_le_rpow (hu_le a) (by positivity)
      _ = f a := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]
  · simp_rw [hu_eq, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]

namespace TauCeti

/-- The pointwise factorization behind the reverse Hölder inequality:
`x ^ p = (x s ^ (p - 1)) ^ p (s ^ p) ^ (1 - p)` for `x ≤ s < ∞`. -/
private lemma rpow_eq_mul_rpow_sub_one_rpow_mul {x s : ℝ≥0∞} (hxs : x ≤ s) (hs : s ≠ ⊤) :
    x ^ p = (x * s ^ (p - 1)) ^ p * (s ^ p) ^ (1 - p) := by
  rcases eq_or_ne s 0 with rfl | hs0
  · rw [nonpos_iff_eq_zero.1 hxs, zero_mul]
    rcases lt_trichotomy p 0 with hp | rfl | hp
    · rw [ENNReal.zero_rpow_of_neg hp, ENNReal.top_rpow_of_pos (by linarith), ENNReal.top_mul_top]
    · simp only [ENNReal.rpow_zero, sub_zero, ENNReal.rpow_one, mul_one]
    · rw [ENNReal.zero_rpow_of_pos hp, zero_mul]
  have hx : x ≠ ⊤ := ne_top_of_le_ne_top hs hxs
  rw [ENNReal.mul_rpow_of_ne_top hx (ENNReal.rpow_ne_top_of_ne_zero hs0 hs), ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul, mul_assoc, ← ENNReal.rpow_add _ _ hs0 hs,
    show (p - 1) * p + p * (1 - p) = 0 by ring, ENNReal.rpow_zero, mul_one]

/-- The reverse Hölder inequality: for `f ≤ s < ∞` a.e., `s` a.e.-measurable and `0 ≤ p ≤ 1`,
`∫⁻ f ^ p ≤ (∫⁻ f s ^ (p - 1)) ^ p (∫⁻ s ^ p) ^ (1 - p)`. -/
private lemma lintegral_rpow_le_lintegral_mul_rpow_sub_one {f s : α → ℝ≥0∞}
    (hs : AEMeasurable s μ) (hfs : ∀ᵐ a ∂μ, f a ≤ s a) (hs_top : ∀ᵐ a ∂μ, s a ≠ ⊤)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∫⁻ a, f a ^ p ∂μ ≤
      (∫⁻ a, f a * s a ^ (p - 1) ∂μ) ^ p * (∫⁻ a, s a ^ p ∂μ) ^ (1 - p) := by
  obtain ⟨g, hg, hgf, hfg⟩ := exists_measurable_le_lintegral_rpow_eq (μ := μ) f hp0
  calc ∫⁻ a, f a ^ p ∂μ = ∫⁻ a, (g a * s a ^ (p - 1)) ^ p * (s a ^ p) ^ (1 - p) ∂μ := by
        rw [hfg]
        refine lintegral_congr_ae ?_
        filter_upwards [hfs, hs_top] with a ha ha'
        exact rpow_eq_mul_rpow_sub_one_rpow_mul ((hgf a).trans ha) ha'
    _ ≤ (∫⁻ a, g a * s a ^ (p - 1) ∂μ) ^ p * (∫⁻ a, s a ^ p ∂μ) ^ (1 - p) :=
        ENNReal.lintegral_mul_norm_pow_le (hg.aemeasurable.mul (hs.pow_const _))
          (hs.pow_const p) hp0 (sub_nonneg.2 hp1) (by ring)
    _ ≤ _ := by
        gcongr with a
        exact hgf a

/-- Taking `p`-th roots in `A ≤ X ^ p F ^ (1 - p)` gives `A ^ (1/p) ≤ X F ^ ((1 - p)/p)`. -/
private lemma rpow_one_div_le_mul_rpow {A X F : ℝ≥0∞} (h : A ≤ X ^ p * F ^ (1 - p))
    (hp : 0 < p) : A ^ (1 / p) ≤ X * F ^ ((1 - p) / p) := by
  have hp' : 0 ≤ 1 / p := one_div_nonneg.2 hp.le
  calc A ^ (1 / p) ≤ (X ^ p * F ^ (1 - p)) ^ (1 / p) := ENNReal.rpow_le_rpow h hp'
    _ = X * F ^ ((1 - p) / p) := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp', ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        mul_one_div_cancel hp.ne', ENNReal.rpow_one, mul_one_div]

/-- **The reverse Minkowski inequality.** For `0 < p ≤ 1` and arbitrary functions
`f g : α → ℝ≥0∞`, `(∫⁻ f ^ p) ^ (1/p) + (∫⁻ g ^ p) ^ (1/p) ≤ (∫⁻ (f + g) ^ p) ^ (1/p)`.
For `p < 1` this reverses Minkowski's inequality; for `p = 1` it is the superadditivity of the
lower Lebesgue integral. -/
theorem lintegral_rpow_add_rpow_le (f g : α → ℝ≥0∞) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (∫⁻ a, f a ^ p ∂μ) ^ (1 / p) + (∫⁻ a, g a ^ p ∂μ) ^ (1 / p) ≤
      (∫⁻ a, (f a + g a) ^ p ∂μ) ^ (1 / p) := by
  -- Replace `f` and `g` by measurable minorants `u` and `v` with the same `p`-th power integrals.
  obtain ⟨u, hu, hu_le, hfu⟩ := exists_measurable_le_lintegral_rpow_eq (μ := μ) f hp0.le
  obtain ⟨v, hv, hv_le, hgv⟩ := exists_measurable_le_lintegral_rpow_eq (μ := μ) g hp0.le
  set F := ∫⁻ a, (u a + v a) ^ p ∂μ
  have hFle : F ^ (1 / p) ≤ (∫⁻ a, (f a + g a) ^ p ∂μ) ^ (1 / p) :=
    ENNReal.rpow_le_rpow (lintegral_mono fun a ↦
      ENNReal.rpow_le_rpow (add_le_add (hu_le a) (hv_le a)) hp0.le) (by positivity)
  refine le_trans ?_ hFle
  rw [hfu, hgv]
  rcases eq_or_ne F ⊤ with hF | hF
  · rw [hF, ENNReal.top_rpow_of_pos (one_div_pos.2 hp0)]
    exact le_top
  have hS : AEMeasurable (fun a ↦ u a + v a) μ := (hu.add hv).aemeasurable
  have hS_top : ∀ᵐ a ∂μ, u a + v a ≠ ⊤ := by
    filter_upwards [ae_lt_top' (hS.pow_const p) hF] with a ha h
    rw [h, ENNReal.top_rpow_of_pos hp0] at ha
    exact lt_irrefl _ ha
  have hsum :
      ∫⁻ a, u a * (u a + v a) ^ (p - 1) ∂μ + ∫⁻ a, v a * (u a + v a) ^ (p - 1) ∂μ = F := by
    have huS : AEMeasurable (fun a ↦ u a * (u a + v a) ^ (p - 1)) μ :=
      hu.aemeasurable.mul (hS.pow_const _)
    rw [← lintegral_add_left' huS]
    refine lintegral_congr_ae ?_
    filter_upwards [hS_top] with a ha
    rw [← add_mul]
    rcases eq_or_ne (u a + v a) 0 with h0 | h0
    · rw [h0, zero_mul, ENNReal.zero_rpow_of_pos hp0]
    · conv_rhs => rw [← add_sub_cancel 1 p, ENNReal.rpow_add _ _ h0 ha, ENNReal.rpow_one]
  have hA := lintegral_rpow_le_lintegral_mul_rpow_sub_one hS
    (ae_of_all _ fun a ↦ le_self_add) hS_top hp0.le hp1
  have hB := lintegral_rpow_le_lintegral_mul_rpow_sub_one hS
    (ae_of_all _ fun a ↦ le_add_self) hS_top hp0.le hp1
  calc (∫⁻ a, u a ^ p ∂μ) ^ (1 / p) + (∫⁻ a, v a ^ p ∂μ) ^ (1 / p)
      ≤ (∫⁻ a, u a * (u a + v a) ^ (p - 1) ∂μ) * F ^ ((1 - p) / p) +
          (∫⁻ a, v a * (u a + v a) ^ (p - 1) ∂μ) * F ^ ((1 - p) / p) :=
        add_le_add (rpow_one_div_le_mul_rpow hA hp0) (rpow_one_div_le_mul_rpow hB hp0)
    _ = F ^ (1 + (1 - p) / p) := by
        rw [← add_mul, hsum, ENNReal.rpow_add_of_nonneg _ _ zero_le_one
          (div_nonneg (sub_nonneg.2 hp1) hp0.le), ENNReal.rpow_one]
    _ = F ^ (1 / p) := by
        congr 1
        field_simp
        ring

end TauCeti
