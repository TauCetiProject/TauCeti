/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Integral.Average

/-!
# Comparing averages

If `0 ≤ f ≤ k (g₁ + g₂)` almost everywhere on `s`, with `g₁` and `g₂` integrable on `s`, then
`⨍_s f ≤ k (⨍_s g₁ + ⨍_s g₂)` (`TauCeti.setAverage_le_mul_add_of_ae_le`). No integrability of
`f` is needed: the bound on `f` makes it integrable when `μ s < ∞`, and every average is `0`
otherwise. This passes pointwise estimates to averages.
In particular `⨍_s ‖g‖² ≤ 2 (⨍_s ‖f‖² + ⨍_s ‖f - g‖²)` for `f` and `g` in `L²` on `s`
(`TauCeti.setAverage_norm_sq_le_two_mul_add`).

A bound `a t` on the average of `‖h‖ ^ k`, `k ≥ 0`, over a set of finite measure, with `t` finite,
bounds the integral of `‖h‖ₑ ^ k` there by `μ s · a t`
(`TauCeti.setLIntegral_enorm_rpow_le_of_setAverage_le`).

The average of a nonnegative function integrable on `t` over a subset `s ⊆ t` is at most
`μ t / μ s` times its average over `t` (`TauCeti.setAverage_le_div_mul_setAverage_of_subset`), the
real-valued form of `TauCeti.setLAverage_le_div_mul_setLAverage_of_subset`.

An integral bound `∫_s f ≤ a ∫_t g` between sets with `μ t = k μ s`, `k > 0`, gives
`⨍_s f ≤ a k ⨍_t g` (`TauCeti.setAverage_le_mul_mul_setAverage_of_setIntegral_le`).
-/

public section

open MeasureTheory
open scoped ENNReal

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

/-- The average of `‖g‖²` over `s` is at most `2 (⨍_s ‖f‖² + ⨍_s ‖f - g‖²)`, for `f` and `g` in
`L²` on `s`, by the pointwise bound `‖g‖² ≤ 2 (‖f‖² + ‖f - g‖²)`. -/
theorem setAverage_norm_sq_le_two_mul_add {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} {s : Set X} {f g : X → E} (hf : MemLp f 2 (μ.restrict s))
    (hg : MemLp g 2 (μ.restrict s)) :
    ⨍ x in s, ‖g x‖ ^ 2 ∂μ ≤
      2 * ((⨍ x in s, ‖f x‖ ^ 2 ∂μ) + ⨍ x in s, ‖f x - g x‖ ^ 2 ∂μ) :=
  setAverage_le_mul_add_of_ae_le (hf.integrable_norm_pow two_ne_zero)
    ((hf.sub hg).integrable_norm_pow two_ne_zero) (ae_of_all _ fun _ => by positivity)
    (ae_of_all _ fun x =>
      (pow_le_pow_left₀ (norm_nonneg _) (norm_le_norm_add_norm_sub (f x) (g x)) 2).trans add_sq_le)

/-- A bound `⨍_s ‖h‖ᵏ ≤ a t` on the mean of `‖h‖ ^ k`, for `k ≥ 0`, `‖h‖ ^ k` integrable on a set
`s` of finite measure, and `t` finite, bounds the integral of `‖h‖ₑ ^ k` over `s` by
`μ s · a t`. -/
theorem setLIntegral_enorm_rpow_le_of_setAverage_le {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] {μ : Measure X} {s : Set X} {h : X → E} {k a : ℝ} {t : ℝ≥0∞}
    (hk : 0 ≤ k) (hs : μ s ≠ ∞) (hi : IntegrableOn (fun x => ‖h x‖ ^ k) s μ) (ht : t ≠ ∞)
    (ha : ⨍ x in s, ‖h x‖ ^ k ∂μ ≤ a * t.toReal) :
    ∫⁻ x in s, ‖h x‖ₑ ^ k ∂μ ≤ μ s * (ENNReal.ofReal a * t) := by
  rw [← measure_mul_setLAverage _ hs, ← ofReal_setAverage_norm_rpow hk hi]
  gcongr
  rw [← ENNReal.ofReal_toReal ht, ← ENNReal.ofReal_mul' ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_le_ofReal ha

/-- The average of a nonnegative function integrable on `t` over a subset `s` of `t` is at most
`μ t / μ s` times its average over `t`. This is the real-valued form of
`TauCeti.setLAverage_le_div_mul_setLAverage_of_subset`; when `μ s = 0` both sides vanish. -/
theorem setAverage_le_div_mul_setAverage_of_subset {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {s t : Set X} {g : X → ℝ} (hst : s ⊆ t) (ht : μ t ≠ ⊤)
    (hg : IntegrableOn g t μ) (hg0 : ∀ᵐ x ∂μ.restrict t, 0 ≤ g x) :
    ⨍ x in s, g x ∂μ ≤ μ.real t / μ.real s * ⨍ x in t, g x ∂μ := by
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
  rcases eq_or_ne (μ.real t) 0 with ht0 | ht0
  · have hs0 : μ.real s = 0 :=
      le_antisymm (ht0 ▸ measureReal_mono hst ht) measureReal_nonneg
    simp [hs0, ht0]
  calc (μ.real s)⁻¹ * ∫ x in s, g x ∂μ ≤ (μ.real s)⁻¹ * ∫ x in t, g x ∂μ :=
        mul_le_mul_of_nonneg_left (setIntegral_mono_set hg hg0 (.of_forall hst))
          (inv_nonneg.2 measureReal_nonneg)
    _ = μ.real t / μ.real s * ((μ.real t)⁻¹ * ∫ x in t, g x ∂μ) := by
        field_simp

/-- **Averages from an integral bound.** If `∫_s f ≤ a ∫_t g` and `μ t = k μ s` with `k > 0` and
`μ s > 0` (in real measure), then `⨍_s f ≤ a k ⨍_t g`. This turns integral estimates between
sets of comparable measure, such as images of a ball under a change of variables, into estimates
of averages. -/
theorem setAverage_le_mul_mul_setAverage_of_setIntegral_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {s t : Set X} {f g : X → ℝ} {a k : ℝ} (hs : 0 < μ.real s) (hk : 0 < k)
    (ht : μ.real t = k * μ.real s) (h : ∫ x in s, f x ∂μ ≤ a * ∫ x in t, g x ∂μ) :
    ⨍ x in s, f x ∂μ ≤ a * k * ⨍ x in t, g x ∂μ := by
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, ht]
  calc (μ.real s)⁻¹ * ∫ x in s, f x ∂μ ≤ (μ.real s)⁻¹ * (a * ∫ x in t, g x ∂μ) :=
        mul_le_mul_of_nonneg_left h (inv_nonneg.2 hs.le)
    _ = _ := by field_simp

end TauCeti
