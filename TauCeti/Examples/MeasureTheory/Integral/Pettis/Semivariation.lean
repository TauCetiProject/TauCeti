/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.MeasureTheory.Integral.Pettis.VectorMeasure
import Mathlib.Analysis.Complex.OperatorNorm
import TauCeti.Analysis.SpecialFunctions.Integrals.AbsSin.Basic

/-!
# The semivariation of a circle arc

For the function `θ ↦ e^{iθ}` on `(0, π]`, with values in the complex plane, the semivariation of
the Pettis vector measure on the whole space is `2`: a real functional `ℓ` of norm at most one
gives `∫_0^π |ℓ (e^{iθ})| dθ = 2 √(ℓ(1)² + ℓ(i)²) ≤ 2`, with equality for the real part. The complex
functional `z ↦ z` gives `∫_0^π |e^{iθ}| dθ = π`.

So over `ℂ` the semivariation can be smaller than the supremum of the integrals `∫ |x' ∘ f| dμ` over
the complex functionals of norm at most one, and the constant `π / 2` in
`TauCeti.setLIntegral_eNorm_le_mul_semivariation_pettisVectorMeasure` cannot be lowered.
-/

public section

open MeasureTheory Set
open Real (cos sin pi_pos)
open scoped ENNReal Real

namespace TauCeti.Examples

/-- The function `θ ↦ e^{iθ}` is Pettis integrable on `(0, π]`. -/
theorem pettisIntegrable_exp_mul_I :
    PettisIntegrable ℂ (fun θ : ℝ ↦ Complex.exp (θ * Complex.I)) (volume.restrict (Ioc 0 π)) :=
  Integrable.pettisIntegrable <|
    ((by fun_prop : Continuous fun θ : ℝ ↦ Complex.exp (θ * Complex.I))
      |>.integrableOn_Icc).mono_set Ioc_subset_Icc_self

/-- The integral of `|ℓ (e^{iθ})|` over `(0, π]`, for a real functional `ℓ` on `ℂ`. -/
private theorem lintegral_eNorm_strongDual_exp_mul_I (ℓ : StrongDual ℝ ℂ) :
    ∫⁻ θ in Ioc 0 π, ‖ℓ (Complex.exp (θ * Complex.I))‖ₑ =
      ENNReal.ofReal (2 * √(ℓ 1 ^ 2 + ℓ Complex.I ^ 2)) := by
  have hℓ (θ : ℝ) : ℓ (Complex.exp (θ * Complex.I)) = ℓ 1 * cos θ + ℓ Complex.I * sin θ := by
    have : Complex.exp (θ * Complex.I) = cos θ • (1 : ℂ) + sin θ • Complex.I := by
      simp [Complex.exp_mul_I]
    rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm, mul_comm (sin θ)]
  have hint : IntegrableOn (fun θ ↦ ℓ 1 * cos θ + ℓ Complex.I * sin θ) (Ioc 0 π) :=
    ((by fun_prop : Continuous fun θ ↦ ℓ 1 * cos θ + ℓ Complex.I * sin θ)
      |>.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  simp_rw [hℓ]
  rw [← ofReal_integral_norm_eq_lintegral_eNorm hint, ← intervalIntegral.integral_of_le pi_pos.le]
  simp_rw [Real.norm_eq_abs]
  rw [integral_abs_mul_cos_add_mul_sin]

/-- The semivariation of the Pettis vector measure of `θ ↦ e^{iθ}` on `(0, π]` is `2`. -/
theorem semivariation_pettisVectorMeasure_exp_mul_I :
    (pettisVectorMeasure _ _ pettisIntegrable_exp_mul_I).semivariation univ = 2 := by
  rw [semivariation_pettisVectorMeasure]
  simp_rw [Measure.restrict_univ, lintegral_eNorm_strongDual_exp_mul_I]
  refine le_antisymm (iSup₂_le fun ℓ hℓ ↦ ?_)
    (le_iSup₂_of_le Complex.reCLM Complex.reCLM_norm.le (by simp))
  -- Testing `ℓ` on `w = ℓ(1) + ℓ(i) i` gives `‖w‖² = ℓ(w) ≤ ‖w‖`.
  set t := √(ℓ 1 ^ 2 + ℓ Complex.I ^ 2) with ht
  have hw : ℓ (ℓ 1 • 1 + ℓ Complex.I • Complex.I) = t ^ 2 := by
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ht, Real.sq_sqrt (by positivity),
      sq, sq]
  have hwn : ‖(ℓ 1 • 1 + ℓ Complex.I • Complex.I : ℂ)‖ = t := by
    simpa [ht] using Complex.norm_add_mul_I (ℓ 1) (ℓ Complex.I)
  have hle := (le_abs_self _).trans (ℓ.le_of_opNorm_le hℓ (ℓ 1 • 1 + ℓ Complex.I • Complex.I))
  rw [hw, hwn, one_mul] at hle
  have : t ≤ 1 := by nlinarith [Real.sqrt_nonneg (ℓ 1 ^ 2 + ℓ Complex.I ^ 2)]
  exact ENNReal.ofReal_le_of_le_toReal (by simpa using this)

/-- **The constant `π / 2` is attained.** For `θ ↦ e^{iθ}` on `(0, π]` there is a complex functional
of norm at most one whose integral is `π / 2` times the semivariation. -/
theorem exists_lintegral_eNorm_strongDual_exp_mul_I_eq :
    ∃ x' : StrongDual ℂ ℂ, ‖x'‖ ≤ 1 ∧
      ∫⁻ θ in univ, ‖x' (Complex.exp ((θ : ℝ) * Complex.I))‖ₑ ∂volume.restrict (Ioc 0 π) =
        ENNReal.ofReal (π / 2) *
          (pettisVectorMeasure _ _ pettisIntegrable_exp_mul_I).semivariation univ := by
  refine ⟨.id ℂ ℂ, ContinuousLinearMap.norm_id_le, ?_⟩
  rw [semivariation_pettisVectorMeasure_exp_mul_I, ← ENNReal.ofReal_ofNat,
    ← ENNReal.ofReal_mul (by positivity)]
  simp [← ofReal_norm, Complex.norm_exp_ofReal_mul_I]

end TauCeti.Examples
