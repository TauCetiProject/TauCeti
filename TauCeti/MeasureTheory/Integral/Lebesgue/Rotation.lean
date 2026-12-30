/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lp
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.RCLike.Basic
import TauCeti.Analysis.SpecialFunctions.Integrals.AbsSin.Basic
import TauCeti.MeasureTheory.Integral.Lebesgue.Support

/-!
# The integral of `|g|` from the real parts of the multiples of `g`

Let `g` be a function with values in `𝕜 = ℝ` or `ℂ`. If `∫ |Re (c g)| dμ ≤ C` for every scalar `c`
with `|c| ≤ 1`, then `∫ |g| dμ ≤ (π / 2) C`
(`TauCeti.lintegral_eNorm_le_of_forall_lintegral_eNorm_re_mul_le`). The measure is arbitrary and `C`
may be infinite.

The proof averages over rotations. For a scalar `z = a + b i`,
`∫_0^π |Re ((cos θ + i sin θ) z)| dθ = ∫_0^π |a cos θ - b sin θ| dθ = 2 |z|`,
so by Tonelli's theorem `2 ∫ |g| dμ` is the integral over `θ ∈ (0, π]` of
`∫ |Re ((cos θ + i sin θ) g)| dμ ≤ C`. Splitting `g` into its real and imaginary parts instead
gives only the constant `2`.
-/

public section

open MeasureTheory Set
open Real (cos sin pi_pos)
open scoped ENNReal Real

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The scalar `cos θ + i sin θ` has norm at most one, also over `ℝ`, where `i = 0`. -/
private theorem norm_cos_add_sin_mul_I_le_one (θ : ℝ) :
    ‖(cos θ + sin θ * RCLike.I : 𝕜)‖ ≤ 1 := by
  rw [← sq_le_one_iff₀ (norm_nonneg _), RCLike.norm_sq_eq_def]
  rcases RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜) with h | h <;> simp [h] <;>
    nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (sin θ)]

/-- The average over rotations: `∫_0^π |Re ((cos θ + i sin θ) z)| dθ = 2 |z|`. -/
private theorem lintegral_eNorm_re_cos_add_sin_mul (z : 𝕜) :
    ∫⁻ θ in Ioc 0 π, ‖RCLike.re ((cos θ + sin θ * RCLike.I : 𝕜) * z)‖ₑ = 2 * ‖z‖ₑ := by
  have hre (θ : ℝ) : RCLike.re ((cos θ + sin θ * RCLike.I : 𝕜) * z) =
      RCLike.re z * cos θ + -RCLike.im z * sin θ := by
    rw [RCLike.mul_re]
    simp only [map_add, RCLike.ofReal_re, RCLike.ofReal_im, RCLike.re_ofReal_mul,
      RCLike.im_ofReal_mul, RCLike.I_re, mul_zero, add_zero, zero_add, mul_assoc, RCLike.I_im']
    ring
  have hint : IntegrableOn (fun θ ↦ RCLike.re z * cos θ + -RCLike.im z * sin θ) (Ioc 0 π) :=
    ((by fun_prop : Continuous fun θ ↦ RCLike.re z * cos θ + -RCLike.im z * sin θ)
      |>.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hnorm : √(RCLike.re z ^ 2 + (-RCLike.im z) ^ 2) = ‖z‖ := by
    rw [neg_sq, sq, sq, ← RCLike.norm_sq_eq_def, Real.sqrt_sq (norm_nonneg z)]
  simp_rw [hre]
  rw [← ofReal_integral_norm_eq_lintegral_eNorm hint, ← intervalIntegral.integral_of_le pi_pos.le]
  simp_rw [Real.norm_eq_abs]
  rw [integral_abs_mul_cos_add_mul_sin, hnorm, ENNReal.ofReal_mul two_pos.le, ofReal_norm,
    ENNReal.ofReal_ofNat]

/-- **The integral of `|g|` from the real parts of the multiples of `g`.** If `∫ |Re (c g)| dμ` is
at most `C` for every scalar `c` of norm at most one, then `∫ |g| dμ` is at most `(π / 2) C`. -/
theorem lintegral_eNorm_le_of_forall_lintegral_eNorm_re_mul_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {g : α → 𝕜} (hg : AEStronglyMeasurable g μ) {C : ℝ≥0∞}
    (h : ∀ c : 𝕜, ‖c‖ ≤ 1 → ∫⁻ x, ‖RCLike.re (c * g x)‖ₑ ∂μ ≤ C) :
    ∫⁻ x, ‖g x‖ₑ ∂μ ≤ ENNReal.ofReal (π / 2) * C := by
  rcases eq_or_ne C ∞ with rfl | hC
  · simp [ENNReal.mul_top, pi_pos]
  have hgi : Integrable g μ := Integrable.re_im_iff.1
    ⟨⟨hg.re, hasFiniteIntegral_iff_eNorm.2 <| by
      simpa using (h 1 (by simp)).trans_lt hC.lt_top⟩,
      ⟨hg.im, hasFiniteIntegral_iff_eNorm.2 <| by
        simpa [RCLike.mul_re] using
          (h (-RCLike.I) (by simpa using RCLike.norm_I_le_one)).trans_lt hC.lt_top⟩⟩
  -- Tonelli's theorem needs a σ-finite measure, so restrict to a set carrying `g`.
  have hT := hgi.aefinStronglyMeasurable
  have hzero : ∀ᵐ x ∂μ, x ∉ hT.sigmaFiniteSet → ‖g x‖ₑ = 0 := by
    filter_upwards [(ae_restrict_iff' hT.measurableSet.compl).1 hT.ae_eq_zero_compl] with x hx hxT
    simp [hx hxT]
  have hmeas : AEMeasurable (Function.uncurry fun (x : α) (θ : ℝ) ↦
      ‖RCLike.re ((cos θ + sin θ * RCLike.I : 𝕜) * g x)‖ₑ)
      ((μ.restrict hT.sigmaFiniteSet).prod (volume.restrict (Ioc 0 π))) := by
    have hc : Continuous fun θ : ℝ ↦ (cos θ + sin θ * RCLike.I : 𝕜) := by fun_prop
    exact ((hc.comp_aestronglyMeasurable measurable_snd.aestronglyMeasurable).mul
      hg.restrict.comp_fst).re.eNorm
  have key : 2 * ∫⁻ x, ‖g x‖ₑ ∂μ ≤ C * ENNReal.ofReal π := by
    calc 2 * ∫⁻ x, ‖g x‖ₑ ∂μ
        = ∫⁻ x in hT.sigmaFiniteSet, (∫⁻ θ in Ioc 0 π,
            ‖RCLike.re ((cos θ + sin θ * RCLike.I : 𝕜) * g x)‖ₑ) ∂μ := by
          simp_rw [lintegral_eNorm_re_cos_add_sin_mul]
          rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
            setLIntegral_eq_lintegral_of_ae_compl_eq_zero hzero]
      _ = ∫⁻ θ in Ioc 0 π, ∫⁻ x in hT.sigmaFiniteSet,
            ‖RCLike.re ((cos θ + sin θ * RCLike.I : 𝕜) * g x)‖ₑ ∂μ := lintegral_lintegral_swap hmeas
      _ ≤ ∫⁻ _ in Ioc 0 π, C := lintegral_mono fun θ ↦
          (setLIntegral_le_lintegral _ _).trans (h _ (norm_cos_add_sin_mul_I_le_one θ))
      _ = C * ENNReal.ofReal π := by simp
  rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat, mul_comm, ← mul_div_assoc,
    ENNReal.le_div_iff_mul_le (by simp) (by simp), mul_comm]
  exact key

end TauCeti
