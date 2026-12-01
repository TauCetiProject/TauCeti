/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Average

/-!
# Comparing averages

If `0 ≤ f ≤ k (g₁ + g₂)` almost everywhere on `s`, with `g₁` and `g₂` integrable on `s`, then
`⨍_s f ≤ k (⨍_s g₁ + ⨍_s g₂)` (`TauCeti.setAverage_le_mul_add_of_ae_le`). No integrability of
`f` is needed: the bound on `f` makes it integrable when `μ s < ∞`, and every average is `0`
otherwise. This passes pointwise estimates to averages.

A bound `⨍⁻_t ‖g‖ₑ ^ p ≤ C (⨍⁻_s ‖g‖ₑ²)^(p / 2)` between averages of powers of the extended norm
gives the same bound for the real averages of `‖g‖ ^ p` and `‖g‖²` when `g` is square integrable
on `s` (`TauCeti.setAverage_norm_rpow_le_of_setLAverage_le`). This reads a reverse Hölder
inequality stated with lower integrals in real averages.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti

/-- An average bounded pointwise by a multiple of a sum: if `0 ≤ f ≤ k (g₁ + g₂)` almost everywhere
on `s`, with `g₁` and `g₂` integrable on `s`, then `⨍_s f ≤ k (⨍_s g₁ + ⨍_s g₂)`. -/
theorem setAverage_le_mul_add_of_ae_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {s : Set X} {f g₁ g₂ : X → ℝ} {k : ℝ} (hg₁ : IntegrableOn g₁ s μ) (hg₂ : IntegrableOn g₂ s μ)
    (hf0 : ∀ᵐ x ∂μ.restrict s, 0 ≤ f x) (h : ∀ᵐ x ∂μ.restrict s, f x ≤ k * (g₁ x + g₂ x)) :
    ⨍ x in s, f x ∂μ ≤ k * ((⨍ x in s, g₁ x ∂μ) + ⨍ x in s, g₂ x ∂μ) := by
  have hI := integral_mono_of_nonneg hf0 ((hg₁.add hg₂).const_mul k) h
  simp only [Pi.add_apply] at hI
  rw [integral_const_mul, integral_add hg₁ hg₂] at hI
  rw [setAverage_eq, setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  calc (μ.real s)⁻¹ * ∫ x in s, f x ∂μ
      ≤ (μ.real s)⁻¹ * (k * ((∫ x in s, g₁ x ∂μ) + ∫ x in s, g₂ x ∂μ)) :=
        mul_le_mul_of_nonneg_left hI (inv_nonneg.2 measureReal_nonneg)
    _ = _ := by ring

/-- A bound `⨍⁻_t ‖g‖ₑ ^ p ≤ C (⨍⁻_s ‖g‖ₑ²)^(p / 2)` between averages of powers of the extended
norm, for `p ≥ 0`, gives the same bound `⨍_t ‖g‖ ^ p ≤ C (⨍_s ‖g‖²)^(p / 2)` for the real
averages when `g` is square integrable on `s` and `μ s ≠ 0`. This reads a reverse Hölder
inequality stated with lower integrals, such as Meyers' estimate, in real averages. -/
theorem setAverage_norm_rpow_le_of_setLAverage_le {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] {μ : Measure X} {s t : Set X} {g : X → E} {p : ℝ} (hp : 0 ≤ p)
    {C : ℝ≥0} (hs : μ s ≠ 0) (hgt : AEStronglyMeasurable g (μ.restrict t))
    (hg : MemLp g 2 (μ.restrict s))
    (h : ⨍⁻ x in t, ‖g x‖ₑ ^ p ∂μ ≤ C * (⨍⁻ x in s, ‖g x‖ₑ ^ (2 : ℝ) ∂μ) ^ (p / 2)) :
    ⨍ x in t, ‖g x‖ ^ p ∂μ ≤ C * (⨍ x in s, ‖g x‖ ^ 2 ∂μ) ^ (p / 2) := by
  have hfin : ⨍⁻ x in s, ‖g x‖ₑ ^ (2 : ℝ) ∂μ ≠ ∞ := by
    rw [setLAverage_eq]
    refine ENNReal.div_ne_top ?_ hs
    exact (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
      hg.eLpNorm_lt_top).ne
  have hR : C * (⨍⁻ x in s, ‖g x‖ₑ ^ (2 : ℝ) ∂μ) ^ (p / 2) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) hfin)
  have hL := ENNReal.toReal_mono hR h
  rw [toReal_setLAverage (hgt.eNorm.pow_const p)
      (ae_of_all _ fun _ => ENNReal.rpow_ne_top_of_nonneg hp eNorm_ne_top),
    ENNReal.toReal_mul, ← ENNReal.toReal_rpow, toReal_setLAverage
      (hg.aestronglyMeasurable.eNorm.pow_const _)
      (ae_of_all _ fun _ => ENNReal.rpow_ne_top_of_nonneg zero_le_two eNorm_ne_top)] at hL
  simpa only [← ENNReal.toReal_rpow, toReal_eNorm, ENNReal.coe_toReal, Real.rpow_two] using hL

end TauCeti
