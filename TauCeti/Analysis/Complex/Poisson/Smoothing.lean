/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Poisson.Fourier
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Topology.Algebra.InfiniteSum.Real

/-!
# Positivity and Fourier summability of Poisson averages

Inside the disc the Poisson kernel is everywhere positive. Thus the Poisson averages
of nonnegative integrable data are strictly positive unless the data vanish almost
everywhere. Their Fourier series converge absolutely, and no Fourier coefficient grows
in modulus. These properties let one use the averages as test functions in inequalities
requiring strict positivity and control of a weighted Fourier energy.
-/

public section

open MeasureTheory ContinuousLinearMap

namespace TauCeti

variable {ρ : ℝ}

/-- At any interior radius the Poisson average of almost everywhere nonnegative data
is positive at each point exactly when the data do not vanish almost everywhere. -/
theorem poissonDilation_pos_iff (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    {f : UnitAddCircle → ℝ} (hf : Integrable f AddCircle.haarAddCircle)
    (hf₀ : 0 ≤ᵐ[AddCircle.haarAddCircle] f) (x : UnitAddCircle) :
    0 < poissonDilation ρ f x ↔ ¬ f =ᵐ[AddCircle.haarAddCircle] 0 := by
  let K (t : UnitAddCircle) := poissonKernel 0 (ρ : ℂ) (AddCircle.toCircle t)
  have hr := (Complex.norm_of_nonneg hρ₀).trans_lt hρ₁
  have hK (t : UnitAddCircle) : 0 < K t := by
    have ht : ‖(AddCircle.toCircle t : ℂ)‖ = 1 := Circle.norm_coe _
    have hne := sub_ne_zero.mpr (ne_of_apply_ne norm (ht.trans_ne hr.ne'))
    unfold K
    rw [poissonKernel_def, sub_zero, sub_zero, ht]
    exact div_pos (sub_pos.mpr (pow_lt_pow_left₀ hr (norm_nonneg _) two_ne_zero))
      (pow_pos (norm_pos_iff.mpr hne) 2)
  have hsub := (AddCircle.haarAddCircle.measurePreserving_sub_left x).quasiMeasurePreserving
  have hnn : 0 ≤ᵐ[AddCircle.haarAddCircle] fun t ↦ K t * f (x - t) :=
    (hsub.ae hf₀).mono fun t ht ↦ mul_nonneg (hK t).le ht
  have hi : Integrable (fun t ↦ K t * f (x - t)) AddCircle.haarAddCircle :=
    ((HasCompactSupport.of_compactSpace _).convolutionExists_left (lsmul ℝ ℝ)
      (continuous_poissonKernel_toCircle hr) hf.locallyIntegrable x).integrable
  simp only [poissonDilation_apply hρ₁.ne, smul_eq_mul]
  rw [lt_iff_le_and_ne, and_iff_right (integral_nonneg_of_ae hnn), ne_comm]
  rw [ne_eq, integral_eq_zero_iff_of_nonneg_ae hnn hi]
  apply not_congr
  constructor
  · intro h
    filter_upwards [hsub.ae h] with t ht
    simpa [sub_sub_cancel, (hK (x - t)).ne'] using ht
  · intro h
    filter_upwards [hsub.ae h] with t ht
    simp [ht]

/-- At every interior radius, integrable data in a complex normed space have a Poisson average
with absolutely summable Fourier coefficients. In an incomplete space the coefficients
vanish by the convention for the Bochner integral. -/
theorem summable_norm_fourierCoeff_poissonDilation {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    {f : UnitAddCircle → E} (hf : Integrable f AddCircle.haarAddCircle) :
    Summable fun n ↦ ‖AddCircle.fourierCoeff (poissonDilation ρ f) n‖ := by
  by_cases hE : CompleteSpace E
  swap
  · simp [AddCircle.fourierCoeff, integral_of_not_completeSpace hE]
  refine ((summable_pow_natAbs hρ₀ hρ₁).mul_right
    (eLpNorm f 1 AddCircle.haarAddCircle).toReal).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      fun n ↦ ?_
  rw [fourierCoeff_poissonDilation hρ₀ hρ₁.le hf, norm_smul, norm_pow,
    Complex.norm_of_nonneg hρ₀]
  exact mul_le_mul_of_nonneg_left (by
    simpa only [toReal_eNorm] using ENNReal.toReal_mono
      (memLp_one_iff_integrable.mpr hf).eLpNorm_ne_top (eNorm_fourierCoeff_le_eLpNorm_one f n))
    (pow_nonneg hρ₀ _)

end TauCeti
