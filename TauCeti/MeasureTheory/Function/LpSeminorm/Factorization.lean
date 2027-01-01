/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Basic.ENNReal.Holder
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import TauCeti.Analysis.Normed.Module.RCLike.Rpow
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp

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
  {p q r : ℝ≥0∞} (𝕜 : Type*) [RCLike 𝕜] [NormedSpace 𝕜 E]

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
  -- A function dominated by `‖φ‖ ^ (r / t)` is in the unit ball of `Lᵗ`.
  have hexp {t : ℝ≥0∞} (ht : t ≠ 0) : t⁻¹ = ENNReal.ofReal (r / t).toReal * r⁻¹ := by
    rw [ENNReal.ofReal_toReal (ENNReal.div_ne_top hr ht), div_eq_mul_inv, mul_comm r, mul_assoc,
      ENNReal.mul_inv_cancel hr₀ hr, mul_one]
  refine ⟨fun x ↦ ((‖φ x‖ ^ (r / p).toReal : ℝ) : 𝕜),
    fun x ↦ ((‖φ x‖ ^ ((r / q).toReal - 1) : ℝ) : 𝕜) • φ x, fun x ↦ ?_, ?_, ?_⟩
  · rcases eq_or_ne (φ x) 0 with hx | hx
    · simp [hx]
    · have hx' : 0 < ‖φ x‖ := norm_pos_iff.2 hx
      rw [smul_smul, ← RCLike.ofReal_mul, ← Real.rpow_add hx',
        show (r / p).toReal + ((r / q).toReal - 1) = 0 by linarith, Real.rpow_zero,
        RCLike.ofReal_one, one_smul]
  · refine (TauCeti.eLpNorm_le_eLpNorm_rpow ENNReal.toReal_nonneg (hpow _) (hexp hp₀)
      (.of_forall fun x ↦ ?_)).trans (ENNReal.rpow_le_one hφ ENNReal.toReal_nonneg)
    rw [RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
  · refine (TauCeti.eLpNorm_le_eLpNorm_rpow ENNReal.toReal_nonneg ((hpow _).smul hφm) (hexp hq₀)
      (.of_forall fun x ↦ ?_)).trans (ENNReal.rpow_le_one hφ ENNReal.toReal_nonneg)
    -- `‖φ‖ ^ (r / q - 1) φ` is the extremal vector of the exponent `r / q + 1`.
    have h := TauCeti.norm_ofReal_rpow_sub_two_smul_le (𝕜 := 𝕜) ((r / q).toReal + 1) (φ x)
    rwa [add_sub_cancel_right, show (r / q).toReal + 1 - 2 = (r / q).toReal - 1 by ring] at h

end MeasureTheory
