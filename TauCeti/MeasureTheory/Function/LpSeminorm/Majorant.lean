/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Norm bounds from integrable power majorants

An integrable function above the difference `‖g‖ᵖ - Cᵖ ‖f‖ᵖ`, with nonpositive
integral, gives the bound `‖g‖ₚ ≤ C ‖f‖ₚ`. This is the common terminal comparison
used for Burkholder certificates and zigzag-concave martingale estimates.
-/

public section

open scoped ENNReal NNReal

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- An integrable majorant of the difference of the `p`th powers of two norms, with
nonpositive integral, yields the corresponding `Lᵖ` bound. The exponent is finite;
zero is allowed, where the seminorm vanishes. -/
theorem MemLp.eLpNorm_le_mul_of_integral_majorant
    {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {f : α → E} {g : α → F} {p : ℝ≥0∞}
    (hf : MemLp f p μ) (hg : MemLp g p μ) (hp : p ≠ ∞) {C : ℝ≥0} {U : α → ℝ}
    (hU : Integrable U μ)
    (hmajorant : ∀ᵐ x ∂μ, ‖g x‖ ^ p.toReal - (C : ℝ) ^ p.toReal * ‖f x‖ ^ p.toReal ≤ U x)
    (hzero : ∫ x, U x ∂μ ≤ 0) : eLpNorm g p μ ≤ C * eLpNorm f p μ := by
  by_cases hp₀ : p = 0
  · subst p
    rw [eLpNorm_exponent_zero hg.aestronglyMeasurable]
    exact zero_le
  have hfi := hf.integrable_norm_rpow hp₀ hp
  have hgi := hg.integrable_norm_rpow hp₀ hp
  have hmoment : (∫ x, ‖g x‖ ^ p.toReal ∂μ) ≤
      (C : ℝ) ^ p.toReal * ∫ x, ‖f x‖ ^ p.toReal ∂μ := by
    have hle := integral_mono_ae (hgi.sub (hfi.const_mul _)) hU hmajorant
    simp only [Pi.sub_apply] at hle
    rw [integral_sub hgi (hfi.const_mul _), integral_const_mul] at hle
    exact sub_nonpos.mp (hle.trans hzero)
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp
  apply (ENNReal.rpow_le_rpow_iff hq).mp
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le,
    hg.eLpNorm_rpow_toReal_eq_enorm_integral (𝕜 := ℝ) hp₀ hp,
    hf.eLpNorm_rpow_toReal_eq_enorm_integral (𝕜 := ℝ) hp₀ hp]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [Real.eNorm_eq_ofReal (integral_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg (g x)) _),
    Real.eNorm_eq_ofReal (integral_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg (f x)) _),
    ENNReal.coe_nnreal_eq C, ENNReal.ofReal_rpow_of_nonneg C.coe_nonneg hq.le,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg C.coe_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hmoment

end MeasureTheory
