/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Basic.ENNReal.Holder
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Factorization in Hölder's inequality

Let `1 / p + 1 / q = 1 / r` with `r ≠ 0`. Hölder's inequality bounds the `Lʳ` seminorm of a product
`ψ χ` of a scalar and a vector-valued function by `‖ψ‖_p ‖χ‖_q`. Conversely, every function `φ` in
the closed unit ball of `Lʳ` with values in a normed space is such a product with `ψ` and `χ` in the
closed unit balls of `Lᵖ` and `L^q` (`MeasureTheory.exists_smul_eq_of_eLpNorm_le_one`): for `r < ∞`
take `ψ = ‖φ‖ ^ (r / p)` and `χ = ‖φ‖ ^ (r / q - 1) φ`. The exponents may be infinite and the
measure is arbitrary.
-/

public section

open scoped ENNReal

namespace MeasureTheory

variable {α E : Type*} [NormedAddCommGroup E] {m : MeasurableSpace α} {μ : Measure α} {φ : α → E}
  {p q r : ℝ≥0∞}

/-- A function dominated by `‖φ‖ ^ (r / p)` is in the unit ball of `Lᵖ` if `φ` is in the unit ball
of `Lʳ`. For `p = ∞` the power is `‖φ‖ ^ 0 = 1`. -/
private theorem eLpNorm_le_one_of_norm_le_rpow {F : Type*} [NormedAddCommGroup F] (hr₀ : r ≠ 0)
    (hr : r ≠ ∞) (hrp : r ≤ p) (hφ : eLpNorm φ r μ ≤ 1) {ψ : α → F} (hψ : AEStronglyMeasurable ψ μ)
    (h : ∀ x, ‖ψ x‖ ≤ ‖φ x‖ ^ (r / p).toReal) : eLpNorm ψ p μ ≤ 1 := by
  have hφm : AEStronglyMeasurable φ μ :=
    aestronglyMeasurable_of_eLpNorm_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top hφ)
  have hp₀ : p ≠ 0 := (pos_iff_ne_zero.2 hr₀ |>.trans_le hrp).ne'
  rcases eq_or_ne p ∞ with rfl | hp
  · rw [eLpNorm_exponent_top hψ]
    refine eLpNormEssSup_le_of_ae_eNorm_bound (.of_forall fun x ↦ ?_)
    simpa [← ofReal_norm] using h x
  have hs : 0 < (r / p).toReal :=
    ENNReal.toReal_pos (ENNReal.div_pos hr₀ hp).ne' (ENNReal.div_ne_top hr hp₀)
  calc eLpNorm ψ p μ ≤ eLpNorm (fun x ↦ ‖φ x‖ ^ (r / p).toReal) p μ :=
        eLpNorm_mono_real hψ h
    _ = eLpNorm φ r μ ^ (r / p).toReal := by
        rw [eLpNorm_norm_rpow φ hφm hs, ENNReal.ofReal_toReal (ENNReal.div_ne_top hr hp₀),
          ENNReal.mul_div_cancel hp₀ hp]
    _ ≤ 1 := ENNReal.rpow_le_one hφ hs.le

variable (𝕜 : Type*) [RCLike 𝕜] [NormedSpace 𝕜 E]

/-- **Factorization in Hölder's inequality.** Let `1 / p + 1 / q = 1 / r` with `r ≠ 0`. Every
function `φ` with values in a normed space and `‖φ‖_r ≤ 1` is a pointwise product `ψ χ` of a scalar
function with `‖ψ‖_p ≤ 1` and a vector-valued function with `‖χ‖_q ≤ 1`. The exponents may be
infinite and the measure is arbitrary. -/
theorem exists_smul_eq_of_eLpNorm_le_one [hpqr : ENNReal.HolderTriple p q r] (hr₀ : r ≠ 0)
    (hφ : eLpNorm φ r μ ≤ 1) : ∃ (ψ : α → 𝕜) (χ : α → E),
      (∀ x, ψ x • χ x = φ x) ∧ eLpNorm ψ p μ ≤ 1 ∧ eLpNorm χ q μ ≤ 1 := by
  have hφm : AEStronglyMeasurable φ μ :=
    aestronglyMeasurable_of_eLpNorm_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top hφ)
  have hinv := hpqr.inv_add_inv_eq_inv
  rcases eq_or_ne r ∞ with rfl | hr
  · obtain ⟨rfl, rfl⟩ : p = ∞ ∧ q = ∞ := by simpa using hinv
    refine ⟨1, φ, fun x ↦ one_smul _ _, ?_, hφ⟩
    rw [eLpNorm_exponent_top aestronglyMeasurable_one]
    exact eLpNormEssSup_le_of_ae_eNorm_bound (.of_forall fun x ↦ by simp)
  have hrp : r ≤ p := ENNReal.inv_le_inv.1 (hinv ▸ le_self_add)
  have hrq : r ≤ q := ENNReal.inv_le_inv.1 (hinv ▸ le_add_self)
  have hp₀ : p ≠ 0 := (pos_iff_ne_zero.2 hr₀ |>.trans_le hrp).ne'
  have hq₀ : q ≠ 0 := (pos_iff_ne_zero.2 hr₀ |>.trans_le hrq).ne'
  have hsum : (r / p).toReal + (r / q).toReal = 1 := by
    rw [← ENNReal.toReal_add (ENNReal.div_ne_top hr hp₀) (ENNReal.div_ne_top hr hq₀),
      div_eq_mul_inv, div_eq_mul_inv, ← mul_add, hinv, ENNReal.mul_inv_cancel hr₀ hr,
      ENNReal.toReal_one]
  have hpow (s : ℝ) : AEStronglyMeasurable (fun x ↦ ((‖φ x‖ ^ s : ℝ) : 𝕜)) μ :=
    RCLike.continuous_ofReal.comp_aestronglyMeasurable
      (hφm.norm.aemeasurable.pow_const s).aestronglyMeasurable
  refine ⟨fun x ↦ ((‖φ x‖ ^ (r / p).toReal : ℝ) : 𝕜),
    fun x ↦ ((‖φ x‖ ^ ((r / q).toReal - 1) : ℝ) : 𝕜) • φ x, fun x ↦ ?_, ?_, ?_⟩
  · rcases eq_or_ne (φ x) 0 with hx | hx
    · simp [hx]
    · have hx' : 0 < ‖φ x‖ := norm_pos_iff.2 hx
      rw [smul_smul, ← RCLike.ofReal_mul, ← Real.rpow_add hx',
        show (r / p).toReal + ((r / q).toReal - 1) = 0 by linarith, Real.rpow_zero,
        RCLike.ofReal_one, one_smul]
  · refine eLpNorm_le_one_of_norm_le_rpow hr₀ hr hrp hφ (hpow _) fun x ↦ ?_
    rw [RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
  · refine eLpNorm_le_one_of_norm_le_rpow hr₀ hr hrq hφ ((hpow _).smul hφm) fun x ↦ ?_
    rcases eq_or_ne (φ x) 0 with hx | hx
    · simp only [hx, smul_zero, norm_zero]
      positivity
    · have hx' : 0 < ‖φ x‖ := norm_pos_iff.2 hx
      have hadd := Real.rpow_add hx' ((r / q).toReal - 1) 1
      rw [Real.rpow_one, sub_add_cancel] at hadd
      rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by positivity), hadd]

end MeasureTheory
