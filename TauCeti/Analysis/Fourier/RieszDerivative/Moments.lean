/-
Copyright (c) 2026 Bora Basa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bora Basa
-/
module

public import TauCeti.Analysis.Fourier.RieszDerivative.Basic
public import TauCeti.Analysis.Fourier.RieszDerivative.FrequencyCutoff
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Fourier.Termwise
import TauCeti.MeasureTheory.Function.Lp.InfiniteSum
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.Analysis.Fourier.Convolution.Moment
import TauCeti.Analysis.Fourier.Continuous

/-!
# Integrable moments of Riesz derivatives of Schwartz tests

For a Schwartz function `f` with values in a complex normed space and order `α ≥ 0`,
the Riesz derivative is integrable with Fourier transform `(2π‖ξ‖)^α • 𝓕 f ξ`.
Its integral vanishes for `α > 0`.

The absolute moment `‖x‖^β * ‖f.rieszDeriv α x‖` is integrable for `-dim E < β < α`.
The zeroth moment is finite even in dimension zero. These bounds allow pairing the derivative,
which need not be Schwartz, with weights singular at zero or growing at infinity.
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
theorem ContDiffBump.exists_integrable_fourier_eq_mul_rpow (χ : ContDiffBump (0 : E)) {α β : ℝ}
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

namespace SchwartzMap

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] (f : 𝓢(E, F))

-- The Bochner integral is zero on incomplete targets.
private theorem rieszDeriv_eq_zero_of_not_completeSpace (hF : ¬ CompleteSpace F) (s : ℝ) :
    f.rieszDeriv s = 0 := by
  funext x
  simp [rieszDeriv_apply, Real.fourierInv_eq, integral_of_not_completeSpace hF]

private theorem integrable_moment_rieszDeriv_of_nonneg [CompleteSpace F]
    {α β : ℝ} (hβ : 0 ≤ β) (hα : β < α) :
    Integrable (fun x ↦ ‖x‖ ^ β * ‖f.rieszDeriv α x‖) := by
  let χ : ContDiffBump (0 : E) := ⟨1, 2, by norm_num, by norm_num⟩
  obtain ⟨K, hi, hw, hk⟩ :=
    χ.exists_integrable_fourier_eq_mul_rpow (hβ.trans_lt hα) (.inl hβ) hα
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

/-- At nonnegative orders the Riesz derivative of a Schwartz function is integrable. -/
theorem integrable_rieszDeriv {s : ℝ} (hs : 0 ≤ s) : Integrable (f.rieszDeriv s) := by
  by_cases hF : CompleteSpace F
  swap
  · simp [f.rieszDeriv_eq_zero_of_not_completeSpace hF]
  rcases hs.eq_or_lt with rfl | hs
  · simpa using f.integrable (μ := volume)
  rw [← integrable_norm_iff (f.uniformContinuous_rieszDeriv s).continuous.aestronglyMeasurable]
  simpa only [Real.rpow_zero, one_mul] using
    f.integrable_moment_rieszDeriv_of_nonneg le_rfl hs

/-- At nonnegative order `α` the absolute moment of the Riesz derivative is finite
for `-dim E < β < α`. For `α > 0` this also covers `β = 0` in dimension zero. -/
theorem integrable_norm_rpow_mul_norm_rieszDeriv {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β ∨ -(Module.finrank ℝ E : ℝ) < β) (hβα : β < α) :
    Integrable (fun x ↦ ‖x‖ ^ β * ‖f.rieszDeriv α x‖) := by
  by_cases h : 0 ≤ β
  · by_cases hF : CompleteSpace F
    · exact f.integrable_moment_rieszDeriv_of_nonneg h hβα
    simp [f.rieszDeriv_eq_zero_of_not_completeSpace hF]
  simpa only [zero_sub, norm_neg] using
    (integrable_norm_sub_rpow_mul_norm_and_integral_le (f.integrable_rieszDeriv hα)
      (ae_le_lpNorm_exponent_top (f.memLp_top_rieszDeriv α)) (le_of_not_ge h)
      (hβ.resolve_left h) 0).1

/-- At nonnegative orders the weighted Fourier transform defining the Riesz derivative
is continuous on the whole frequency space. -/
theorem continuous_rieszDeriv_symbol_smul_fourier {s : ℝ} (hs : 0 ≤ s) :
    Continuous (fun ξ ↦ (2 * π * ‖ξ‖) ^ s • 𝓕 f ξ) := by
  have h : Continuous (fun ξ : E ↦ (2 * π * ‖ξ‖) ^ s) :=
    Continuous.rpow_const (by fun_prop) (fun _ ↦ Or.inr hs)
  exact h.smul (𝓕 f).continuous

/-- At nonnegative orders the Fourier transform of the Riesz derivative is the Fourier
transform of the test multiplied by the symbol `(2π‖ξ‖)^s`. -/
theorem fourier_rieszDeriv {s : ℝ} (hs : 0 ≤ s) :
    𝓕 (f.rieszDeriv s) = fun ξ ↦ (2 * π * ‖ξ‖) ^ s • 𝓕 f ξ := by
  by_cases hF : CompleteSpace F
  swap
  · funext ξ
    simp [SchwartzMap.fourier_coe, Real.fourier_eq, integral_of_not_completeSpace hF]
  have hi := f.integrable_rieszDeriv hs
  rcases hs.eq_or_lt with rfl | hs
  · ext ξ
    simp [SchwartzMap.fourier_coe]
  have hm := f.integrable_rieszDeriv_symbol_smul_fourier
    (lt_of_le_of_lt (neg_nonpos.mpr (by positivity)) hs)
  have he := funext (f.rieszDeriv_apply s)
  rw [he] at hi ⊢
  refine (f.continuous_rieszDeriv_symbol_smul_fourier hs.le).fourier_fourierInv_eq hm ?_
  simpa only [fourierInv_eq_fourier_neg, neg_neg] using hi.comp_neg

/-- At positive orders the Riesz derivative of a Schwartz function has integral zero. -/
theorem integral_rieszDeriv {s : ℝ} (hs : 0 < s) :
    ∫ x, f.rieszDeriv s x = 0 := by
  simpa [Real.fourier_apply_zero, zero_rpow hs.ne'] using congrFun (f.fourier_rieszDeriv hs.le) 0

end SchwartzMap
