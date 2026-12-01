/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.Count

/-!
# Hölder inequalities for finite `Lᵖ` spaces

Using the counting-measure bridge `TauCeti.ofReal_norm_toLp_eq_eLpNorm_count` and Mathlib's
`MeasureTheory.eLpNorm_smul_le_mul_eLpNorm` and `MeasureTheory.eLpNorm_norm_rpow`, this file proves
the log-convex interpolation Hölder inequality (`TauCeti.norm_toLp_rpow_mul_rpow_le`) for finite
`PiLp` norms.
-/

public section

open scoped ENNReal

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-- Log-convex Hölder inequality for finite `Lᵖ` norms under the complex interpolation relation
`q⁻¹ = (1 - θ) / q₀ + θ / q₁` with `0 ≤ θ ≤ 1` and nonzero exponents `q₀, q₁`. -/
theorem norm_toLp_rpow_mul_rpow_le {q₀ q₁ q : ℝ≥0∞} (hq₀ : q₀ ≠ 0) (hq₁ : q₁ ≠ 0)
    {θ : ℝ} (hθ : θ ∈ Set.Icc 0 1)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹) {a b : ι → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    ‖WithLp.toLp q (fun i ↦ a i ^ (1 - θ) * b i ^ θ)‖ ≤
      ‖WithLp.toLp q₀ a‖ ^ (1 - θ) * ‖WithLp.toLp q₁ b‖ ^ θ := by
  -- Handle the endpoint cases `θ = 0` and `θ = 1` directly.
  rcases eq_or_lt_of_le hθ.1 with rfl | hθ₀
  · have hq_eq : q = q₀ := by
      have h' : q⁻¹ = q₀⁻¹ := by simpa using hq
      rw [← inv_inv q, h', inv_inv]
    subst hq_eq
    simpa only [sub_zero, Real.rpow_one, Real.rpow_zero, mul_one] using
      (le_rfl : ‖WithLp.toLp q a‖ ≤ ‖WithLp.toLp q a‖)
  rcases eq_or_lt_of_le hθ.2 with rfl | hθ₁
  · have hq_eq : q = q₁ := by
      have h' : q⁻¹ = q₁⁻¹ := by simpa using hq
      rw [← inv_inv q, h', inv_inv]
    subst hq_eq
    simpa only [sub_self, Real.rpow_zero, Real.rpow_one, one_mul] using
      (le_rfl : ‖WithLp.toLp q b‖ ≤ ‖WithLp.toLp q b‖)
  -- For `0 < θ < 1`, apply `eLpNorm` Hölder under the counting measure.
  let : MeasurableSpace ι := ⊤
  have : MeasurableSingletonClass ι := ⟨fun _ ↦ trivial⟩
  have h1θ_pos : 0 < 1 - θ := sub_pos.2 hθ₁
  have h1θ_ne0 : ENNReal.ofReal (1 - θ) ≠ 0 := (ENNReal.ofReal_pos.2 h1θ_pos).ne'
  have hθ_ne0 : ENNReal.ofReal θ ≠ 0 := (ENNReal.ofReal_pos.2 hθ₀).ne'
  have hq_ne : q ≠ 0 := ENNReal.inv_ne_top.1 (by
    rw [hq]
    exact ENNReal.add_ne_top.2
      ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.2 hq₀),
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.2 hq₁)⟩)
  have : ENNReal.HolderTriple (q₀ / ENNReal.ofReal (1 - θ)) (q₁ / ENNReal.ofReal θ) q :=
    ⟨by rw [ENNReal.inv_div (.inl ENNReal.ofReal_ne_top) (.inl h1θ_ne0),
      ENNReal.inv_div (.inl ENNReal.ofReal_ne_top) (.inl hθ_ne0),
      div_eq_mul_inv, div_eq_mul_inv, hq]⟩
  rw [← ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (Real.rpow_nonneg (PiLp.norm_nonneg' _) _)
        (Real.rpow_nonneg (PiLp.norm_nonneg' _) _)),
    ofReal_norm_toLp_eq_eLpNorm_count hq_ne,
    ENNReal.ofReal_mul (Real.rpow_nonneg (PiLp.norm_nonneg' _) _),
    ← ENNReal.ofReal_rpow_of_nonneg (PiLp.norm_nonneg' _) h1θ_pos.le,
    ← ENNReal.ofReal_rpow_of_nonneg (PiLp.norm_nonneg' _) hθ₀.le,
    ofReal_norm_toLp_eq_eLpNorm_count hq₀, ofReal_norm_toLp_eq_eLpNorm_count hq₁]
  have hab : (fun i ↦ a i ^ (1 - θ) * b i ^ θ) =
      (fun i ↦ ‖a i‖ ^ (1 - θ)) • (fun i ↦ ‖b i‖ ^ θ) := by
    ext i
    rw [Pi.smul_apply', smul_eq_mul, Real.norm_of_nonneg (ha i), Real.norm_of_nonneg (hb i)]
  rw [hab]
  refine (MeasureTheory.eLpNorm_smul_le_mul_eLpNorm
    (p := q₀ / ENNReal.ofReal (1 - θ)) (q := q₁ / ENNReal.ofReal θ)
    .of_discrete .of_discrete).trans_eq ?_
  rw [MeasureTheory.eLpNorm_norm_rpow a .of_discrete h1θ_pos,
    MeasureTheory.eLpNorm_norm_rpow b .of_discrete hθ₀,
    ENNReal.div_mul_cancel h1θ_ne0 ENNReal.ofReal_ne_top,
    ENNReal.div_mul_cancel hθ_ne0 ENNReal.ofReal_ne_top]

end TauCeti
