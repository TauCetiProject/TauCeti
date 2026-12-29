/-
Copyright (c) 2026 Bora Basa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bora Basa
-/
module

public import TauCeti.Analysis.Fourier.RieszDerivative.Basic
public import TauCeti.Analysis.Fourier.RieszDerivative.FrequencyCutoff
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Fourier.Termwise
import TauCeti.MeasureTheory.Function.Lp.InfiniteSum
import TauCeti.Analysis.Fourier.Convolution.Moment
import TauCeti.Analysis.Fourier.Continuous

/-!
# Integrable moments of Riesz derivatives of Schwartz tests

Away from the origin the symbol is smooth and has polynomial growth with its derivatives.
Near the origin the inverse transform of a dyadic shell at scale 2⁻ⁿ has absolute moment
of order β proportional to 2⁻ⁿ⁽ᵅ⁻ᵝ⁾. This gives an integrable convolution kernel for
the low frequencies. Convolution then gives the same moment for Riesz derivatives of
Schwartz tests with values in a complex normed space.
-/

public section
open scoped FourierTransform SchwartzMap
open MeasureTheory Real

open TauCeti TauCeti.RieszCutoff SchwartzMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The cutoff of a positive power of the frequency has an integrable inverse
transform with any prescribed absolute moment below that power and above minus the
dimension. The zeroth moment is also allowed in dimension zero. -/
theorem ContDiffBump.exists_integrable_rieszCutoff (χ : ContDiffBump (0 : E)) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β ∨ -(Module.finrank ℝ E : ℝ) < β) (hβα : β < α) :
    ∃ K : E → ℂ, Integrable K ∧ (Integrable fun x ↦ ‖x‖ ^ β * ‖K x‖) ∧
      ∀ ξ, 𝓕 K ξ = ((χ ξ * (2 * π * ‖ξ‖) ^ α : ℝ) : ℂ) := by
  let k := χ.littlewoodPaleyPiece (contDiffOn_ofReal_two_pi_mul_norm_rpow α) 0
  let F : ℕ → E → ℂ := fun n ↦ dyadicPiece α k n
  have hi (n : ℕ) : Integrable (F n) := (dyadicPiece α k n).integrable
  have hs : Summable fun n ↦ ∫ x, ‖F n x‖ := by
    simpa only [F, Real.rpow_zero, one_mul] using
      (summable_moment_dyadicPiece (.inl le_rfl) hα k).2
  obtain ⟨hw, hm⟩ := summable_moment_dyadicPiece hβ hβα k
  refine ⟨_, integrable_tsum_of_summable_integral_norm hi hs,
    integrable_norm_rpow_mul_norm_tsum (fun n ↦ (hi n).aestronglyMeasurable) hw hm, fun ξ ↦ ?_⟩
  have ht := hasSum_fourier_of_summable_integral_norm hi hs ξ
  simp only [F, fourier_dyadicPiece] at ht
  exact ht.unique (hasSum_annulus hα.ne' χ ξ)

/-- The Riesz derivative of a Schwartz function has every nonnegative moment
strictly below the order of the derivative. -/
theorem SchwartzMap.integrable_norm_rpow_mul_norm_rieszDeriv {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] (f : 𝓢(E, F))
    {α β : ℝ} (hβ : 0 ≤ β) (hα : β < α) :
    Integrable (fun x ↦ ‖x‖ ^ β * ‖f.rieszDeriv α x‖) := by
  -- On incomplete targets the Bochner integral defining the derivative is zero.
  by_cases hF : CompleteSpace F
  swap
  · simp [rieszDeriv_apply, Real.fourierInv_eq, integral_of_not_completeSpace hF]
  let χ : ContDiffBump (0 : E) := ⟨1, 2, by norm_num, by norm_num⟩
  obtain ⟨K, hi, hw, hk⟩ :=
    χ.exists_integrable_rieszCutoff (hβ.trans_lt hα) (.inl hβ) hα
  obtain ⟨g, hg⟩ := exists_schwartz_highFreq α χ (𝓕 f)
  let l : E → F := fun ξ ↦ 𝓕 K ξ • 𝓕 f ξ
  let m : E → F := fun ξ ↦ (2 * π * ‖ξ‖) ^ α • 𝓕 f ξ
  have hm : Integrable m := f.integrable_rieszDeriv_symbol_smul_fourier
    (lt_of_le_of_lt (neg_nonpos.mpr (by positivity)) (hβ.trans_lt hα))
  have he : m = l + (g : E → F) := by
    funext ξ
    simp only [m, l, hk, Pi.add_apply, hg, Complex.coe_smul]
    rw [← add_smul, ← add_mul, add_sub_cancel, one_mul]
  have hl : Integrable l := by
    rw [he] at hm
    simpa using hm.sub (g.integrable (μ := volume))
  dsimp only [m] at he
  have hinv (x : E) : f.rieszDeriv α x = 𝓕⁻ l x + 𝓕⁻ g x := by
    rw [rieszDeriv_apply, he, hl.fourierInv_add g.integrable, Pi.add_apply,
      SchwartzMap.fourierInv_coe]
  have ha := integrable_norm_rpow_mul_norm_fourierInv_bilin
    (ContinuousLinearMap.lsmul ℂ ℂ) hβ hi hw f
  simp only [ContinuousLinearMap.lsmul_apply] at ha
  have hb := (𝓕⁻ g).integrable_norm_rpow_mul_norm (μ := volume) hβ
  refine (ha.add hb).mono' ?_ (.of_forall fun x ↦ ?_)
  · exact (measurable_norm.pow_const β).aestronglyMeasurable.mul
      (f.uniformContinuous_rieszDeriv α).continuous.norm.aestronglyMeasurable
  · rw [Real.norm_of_nonneg (by positivity), hinv, Pi.add_apply, ← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
