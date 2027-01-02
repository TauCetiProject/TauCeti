/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Integrals of comparable functions

## Main results

* `MeasureTheory.Integrable.mul_of_le_const_mul`: if `φ v` is integrable and `0 ≤ u ≤ C v`, then
  `φ u` is integrable.
* `MeasureTheory.setIntegral_le_mul_integral_of_le_const_mul`: if `u ≤ C v` and `v ≤ B u`, and `s`
  carries at most the share `η` of `∫ v`, then it carries at most the share `C η B` of `∫ u`.
* `MeasureTheory.abs_integral_sub_const_mul_integral_le`: if `|v - c u|` is at most `K u` on a
  measurable set `s` and at most `κ u` off it, then `|∫ v - c ∫ u| ≤ K ∫_s u + κ ∫_{sᶜ} u`.
-/

public section

open Set

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {u v : α → ℝ}

/-- If `φ v` is integrable and `0 ≤ u ≤ C v` almost everywhere, then `φ u` is integrable. -/
theorem Integrable.mul_of_le_const_mul {φ : α → ℝ} {C : ℝ} (hv : Integrable (fun x ↦ φ x * v x) μ)
    (hφ : AEStronglyMeasurable φ μ) (hum : AEStronglyMeasurable u μ) (hu : 0 ≤ᵐ[μ] u)
    (huv : ∀ᵐ x ∂μ, u x ≤ C * v x) : Integrable (fun x ↦ φ x * u x) μ := by
  refine (hv.const_mul C).mono (hφ.mul hum) ?_
  filter_upwards [hu, huv] with x hux huvx
  rw [mul_left_comm, norm_mul, norm_mul (φ x) (C * v x), Real.norm_of_nonneg hux]
  exact mul_le_mul_of_nonneg_left (huvx.trans (le_abs_self _)) (norm_nonneg _)

/-- Let `u` and `v` be integrable with `u ≤ C v` and `v ≤ B u` almost everywhere, `C ≥ 0`. If
`∫_s v ≤ η ∫ v` with `η ≥ 0`, then `∫_s u ≤ C η B ∫ u`. -/
theorem setIntegral_le_mul_integral_of_le_const_mul {s : Set α} (hu : Integrable u μ)
    (hv : Integrable v μ) {B C η : ℝ} (hC : 0 ≤ C) (hη : 0 ≤ η) (huv : ∀ᵐ x ∂μ, u x ≤ C * v x)
    (hvu : ∀ᵐ x ∂μ, v x ≤ B * u x) (hs : ∫ x in s, v x ∂μ ≤ η * ∫ x, v x ∂μ) :
    ∫ x in s, u x ∂μ ≤ C * η * B * ∫ x, u x ∂μ := by
  have h1 : ∫ x in s, u x ∂μ ≤ C * ∫ x in s, v x ∂μ := by
    rw [← integral_const_mul]
    exact integral_mono_ae hu.integrableOn (hv.const_mul C).integrableOn (ae_restrict_of_ae huv)
  have h2 : ∫ x, v x ∂μ ≤ B * ∫ x, u x ∂μ := by
    rw [← integral_const_mul]
    exact integral_mono_ae hv (hu.const_mul B) hvu
  calc ∫ x in s, u x ∂μ ≤ C * (η * (B * ∫ x, u x ∂μ)) := h1.trans <|
        mul_le_mul_of_nonneg_left (hs.trans (mul_le_mul_of_nonneg_left h2 hη)) hC
    _ = C * η * B * ∫ x, u x ∂μ := by ring

/-- Let `u` be integrable and `v` almost everywhere strongly measurable, and let `|v - c u|` be at
most `K u` almost everywhere on a measurable set `s` and at most `κ u` almost everywhere off `s`.
Then `|∫ v - c ∫ u| ≤ K ∫_s u + κ ∫_{sᶜ} u`. -/
theorem abs_integral_sub_const_mul_integral_le {s : Set α} (hs : MeasurableSet s)
    (hu : Integrable u μ) (hv : AEStronglyMeasurable v μ) {c K κ : ℝ}
    (hin : ∀ᵐ x ∂μ.restrict s, |v x - c * u x| ≤ K * u x)
    (hout : ∀ᵐ x ∂μ.restrict sᶜ, |v x - c * u x| ≤ κ * u x) :
    |(∫ x, v x ∂μ) - c * ∫ x, u x ∂μ| ≤ K * (∫ x in s, u x ∂μ) + κ * ∫ x in sᶜ, u x ∂μ := by
  have hdm : AEStronglyMeasurable (fun x ↦ |v x - c * u x|) μ :=
    (hv.sub (hu.const_mul c).aestronglyMeasurable).norm
  have hds : IntegrableOn (fun x ↦ |v x - c * u x|) s μ :=
    (hu.const_mul K).integrableOn.mono' hdm.restrict (by simpa only [Real.norm_eq_abs, abs_abs])
  have hdc : IntegrableOn (fun x ↦ |v x - c * u x|) sᶜ μ :=
    (hu.const_mul κ).integrableOn.mono' hdm.restrict (by simpa only [Real.norm_eq_abs, abs_abs])
  have hd : Integrable (fun x ↦ |v x - c * u x|) μ := by
    simpa only [union_compl_self, integrableOn_univ] using hds.union hdc
  have hvi : Integrable v μ := by
    refine (((integrable_norm_iff (hv.sub (hu.const_mul c).aestronglyMeasurable)).1 hd).add
      (hu.const_mul c)).congr (.of_forall fun x ↦ ?_)
    simp
  rw [← integral_const_mul, ← integral_sub hvi (hu.const_mul c), ← integral_const_mul,
    ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans ?_
  rw [← integral_add_compl hs hd]
  exact add_le_add (integral_mono_ae hds (hu.const_mul K).integrableOn hin)
    (integral_mono_ae hdc (hu.const_mul κ).integrableOn hout)

end MeasureTheory
