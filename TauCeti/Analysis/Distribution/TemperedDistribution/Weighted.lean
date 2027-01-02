/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.TemperedDistribution
public import TauCeti.Analysis.Distribution.TemperedDistribution.Dilation
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
-- The public pushforwardCLM_apply assumes finite dimension even for negation.
import all TauCeti.Analysis.Distribution.SchwartzSpace.ChangeOfVariables
import TauCeti.Analysis.Distribution.TemperateGrowth
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Weighted

/-!
# Functions of polynomial growth as tempered distributions

For a measure `μ` of temperate growth, a function `g` with values in a complex Banach space
need only be integrable after division by some power of `1 + ‖x‖²` to act on Schwartz functions
by integration. This includes `log |x|` on the line with Lebesgue measure.

`TemperedDistribution.ofIntegrableWeighted g k μ` multiplies the `L¹` distribution of the
weighted function by the polynomial weight. The pairing is the absolutely convergent integral
of `φ • g`. The exponent disappears from the pairing, and two admissible functions define
the same distribution exactly when they agree almost everywhere in finite dimension.

For an additive Haar measure the dilation `u ↦ u (a ·)` of `TemperedDistribution.dilate` acts on
`ofIntegrableWeighted g k μ` by composing `g` with `x ↦ a • x`
(`TemperedDistribution.dilate_ofIntegrableWeighted`), whether or not `g` is admissible.
For any negation-invariant measure of temperate growth, reflection composes `g` with negation
(`TemperedDistribution.reflect_ofIntegrableWeighted`).

## References

* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Example 2.3.10, p. 124.
-/

public noncomputable section

open MeasureTheory
open scoped SchwartzMap ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] {g f : E → F} {k l : ℕ}

namespace TemperedDistribution

variable [NormedSpace ℂ F] [CompleteSpace F]

open scoped Classical in
/-- The tempered distribution of `g` for `μ` (defaulting to volume) when `(1 + ‖x‖²)⁻ᵏ • g`
is integrable for `μ`, and zero otherwise. -/
def ofIntegrableWeighted (g : E → F) (k : ℕ)
    (μ : Measure E := by volume_tac) [μ.HasTemperateGrowth] : 𝓢'(E, F) :=
  if hg : Integrable (fun x ↦ ((1 + ‖x‖ ^ 2) ^ k)⁻¹ • g x) μ then
    smulLeftCLM F (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ k : ℝ) : ℂ)) (hg.toL1 _)
  else 0

section TemperateGrowth

variable {μ : Measure E} [μ.HasTemperateGrowth]

/-- Recover the distribution as a polynomial multiplier applied to the weighted `L¹` class. -/
theorem ofIntegrableWeighted_of_integrable
    (hg : Integrable (fun x ↦ ((1 + ‖x‖ ^ 2) ^ k)⁻¹ • g x) μ) :
    ofIntegrableWeighted g k μ =
      smulLeftCLM F (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ k : ℝ) : ℂ)) (hg.toL1 _) := by
  rw [ofIntegrableWeighted, dite_eq_left hg]

/-- If the specified weight does not give an integrable function the result is zero. -/
@[simp]
theorem ofIntegrableWeighted_of_not_integrable
    (hg : ¬ Integrable (fun x ↦ ((1 + ‖x‖ ^ 2) ^ k)⁻¹ • g x) μ) :
    ofIntegrableWeighted g k μ = 0 := by
  rw [ofIntegrableWeighted, dite_eq_right hg]

/-- The action of a weighted integrable function on a Schwartz test is the unweighted pairing. -/
@[simp]
theorem ofIntegrableWeighted_apply
    (hg : Integrable (fun x ↦ ((1 + ‖x‖ ^ 2) ^ k)⁻¹ • g x) μ) (φ : 𝓢(E, ℂ)) :
    ofIntegrableWeighted g k μ φ = ∫ x, φ x • g x ∂μ := by
  have hw : (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ k : ℝ) : ℂ)).HasTemperateGrowth := by
    simpa only [Real.rpow_natCast] using
      TauCeti.hasTemperateGrowth_ofReal_one_add_norm_sq_rpow (H := E) k
  rw [ofIntegrableWeighted_of_integrable hg, Lp.smulLeftCLM_toTemperedDistribution_apply hw]
  refine integral_congr_ae ?_
  filter_upwards [hg.coeFn_toL1] with x hx
  rw [hx, Complex.coe_smul, smul_inv_smul₀ (by positivity)]

/-- The zero function defines the zero tempered distribution for every exponent. -/
@[simp]
theorem ofIntegrableWeighted_zero (k : ℕ) :
    ofIntegrableWeighted (0 : E → F) k μ = 0 := by
  ext φ
  rw [ofIntegrableWeighted_apply (by simp)]
  simp

/-- Scalar multiplication of the function commutes with taking its tempered distribution. -/
@[simp]
theorem ofIntegrableWeighted_smul (c : ℂ) (g : E → F) (k : ℕ) :
    ofIntegrableWeighted (c • g) k μ = c • ofIntegrableWeighted g k μ := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  by_cases hg : Integrable (fun x ↦ ((1 + ‖x‖ ^ 2) ^ k)⁻¹ • g x) μ
  · have hcg : Integrable (fun x ↦ ((1 + ‖x‖ ^ 2) ^ k)⁻¹ • (c • g) x) μ := by
      refine (hg.smul c).congr (.of_forall fun x ↦ ?_)
      simp only [Pi.smul_apply]
      exact smul_comm _ _ _
    ext φ
    rw [smul_apply, ofIntegrableWeighted_apply hcg, ofIntegrableWeighted_apply hg,
      ← integral_smul]
    simp only [Pi.smul_apply, smul_comm c]
  · have hcg : ¬ Integrable (fun x ↦ ((1 + ‖x‖ ^ 2) ^ k)⁻¹ • (c • g) x) μ := by
      simpa only [Pi.smul_apply, smul_comm _ c, ← Pi.smul_def, integrable_smul_iff hc] using hg
    rw [ofIntegrableWeighted_of_not_integrable hg, ofIntegrableWeighted_of_not_integrable hcg,
      smul_zero]

/-- Almost everywhere equal functions give the same distribution for any admissible exponents. -/
theorem ofIntegrableWeighted_congr_ae
    (hf : Integrable (fun x ↦ ((1 + ‖x‖ ^ 2) ^ k)⁻¹ • f x) μ)
    (hg : Integrable (fun x ↦ ((1 + ‖x‖ ^ 2) ^ l)⁻¹ • g x) μ) (h : f =ᵐ[μ] g) :
    ofIntegrableWeighted f k μ = ofIntegrableWeighted g l μ := by
  ext φ
  rw [ofIntegrableWeighted_apply hf, ofIntegrableWeighted_apply hg]
  exact integral_congr_ae (h.mono fun x hx ↦ congrArg (φ x • ·) hx)

/-- Almost everywhere equal functions give the same distribution for a common exponent, whether
or not they are admissible for it. -/
theorem ofIntegrableWeighted_congr (h : f =ᵐ[μ] g) (k : ℕ) :
    ofIntegrableWeighted f k μ = ofIntegrableWeighted g k μ := by
  have hfg : (fun x ↦ ((1 + ‖x‖ ^ 2) ^ k)⁻¹ • f x) =ᵐ[μ]
      fun x ↦ ((1 + ‖x‖ ^ 2) ^ k)⁻¹ • g x := h.mono fun x hx ↦ by simp only [hx]
  by_cases hf : Integrable (fun x ↦ ((1 + ‖x‖ ^ 2) ^ k)⁻¹ • f x) μ
  · exact ofIntegrableWeighted_congr_ae hf (hf.congr hfg) h
  · rw [ofIntegrableWeighted_of_not_integrable hf,
      ofIntegrableWeighted_of_not_integrable fun hg ↦ hf (hg.congr hfg.symm)]

/-- Increasing an admissible exponent preserves the tempered distribution. -/
theorem ofIntegrableWeighted_eq_of_le
    (hg : Integrable (fun x ↦ ((1 + ‖x‖ ^ 2) ^ k)⁻¹ • g x) μ) (hkl : k ≤ l) :
    ofIntegrableWeighted g l μ = ofIntegrableWeighted g k μ :=
  ofIntegrableWeighted_congr_ae (hg.inv_one_add_norm_sq_pow_smul_of_le hkl) hg .rfl

/-- For admissible exponents, equality of distributions is almost everywhere equality of the
underlying functions, even if the two exponents differ. -/
theorem ofIntegrableWeighted_eq_iff [FiniteDimensional ℝ E]
    (hf : Integrable (fun x ↦ ((1 + ‖x‖ ^ 2) ^ k)⁻¹ • f x) μ)
    (hg : Integrable (fun x ↦ ((1 + ‖x‖ ^ 2) ^ l)⁻¹ • g x) μ) :
    ofIntegrableWeighted f k μ = ofIntegrableWeighted g l μ ↔ f =ᵐ[μ] g := by
  refine ⟨fun h ↦ ?_, ofIntegrableWeighted_congr_ae hf hg⟩
  have := Measure.HasTemperateGrowth.isFiniteMeasureOnCompacts μ
  refine ae_eq_of_integral_contDiff_smul_eq hf.locallyIntegrable_of_inv_one_add_norm_sq_pow_smul
    hg.locallyIntegrable_of_inv_one_add_norm_sq_pow_smul fun ψ hψ hc ↦ ?_
  have hcomp : HasCompactSupport (Complex.ofRealCLM ∘ ψ) :=
    hc.comp_left (map_zero Complex.ofRealCLM)
  have he := DFunLike.congr_fun h (hcomp.toSchwartzMap (by fun_prop))
  simpa [ofIntegrableWeighted_apply hf, ofIntegrableWeighted_apply hg] using he

/-- For a negation-invariant measure of temperate growth, reflection of the distribution
of `g` is the distribution of `x ↦ g (-x)`, with the same exponent. -/
@[simp]
theorem reflect_ofIntegrableWeighted [μ.IsNegInvariant] (g : E → F) (k : ℕ) :
    reflect F (ofIntegrableWeighted g k μ) = ofIntegrableWeighted (fun x ↦ g (-x)) k μ := by
  by_cases hg : Integrable (fun x ↦ ((1 + ‖x‖ ^ 2) ^ k)⁻¹ • g x) μ
  · have hn : Integrable (fun x ↦ ((1 + ‖x‖ ^ 2) ^ k)⁻¹ • g (-x)) μ := by
      simpa only [norm_neg] using hg.comp_neg
    ext φ
    erw [reflect_def, compCLM_apply_apply, ofIntegrableWeighted_apply hg,
      ofIntegrableWeighted_apply hn]
    have hdet (x : E) : |(fderiv ℝ Neg.neg x).det| = 1 := by
      rw [show fderiv ℝ Neg.neg x = -ContinuousLinearMap.id ℝ E from
        (hasFDerivAt_id x).neg.fderiv, ContinuousLinearMap.det,
        ContinuousLinearMap.toLinearMap_neg, ← neg_one_smul ℝ, LinearMap.det_smul]
      simp [abs_pow]
    simpa [SchwartzMap.pushforwardCLM, hdet, SchwartzMap.smulLeftCLM_const] using
      integral_neg_eq_self (fun x ↦ φ x • g (-x)) μ
  · have hn : ¬ Integrable (fun x ↦ ((1 + ‖x‖ ^ 2) ^ k)⁻¹ • g (-x)) μ := by
      intro h
      exact hg (by simpa only [norm_neg, neg_neg] using h.comp_neg)
    rw [ofIntegrableWeighted_of_not_integrable hg, ofIntegrableWeighted_of_not_integrable hn,
      map_zero]

end TemperateGrowth

section Dilation

variable [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- For an additive Haar measure, the dilation `u ↦ u (a ·)` of the tempered distribution of `g`
is the tempered distribution of `x ↦ g (a • x)`, with the same exponent. -/
@[simp]
theorem dilate_ofIntegrableWeighted {a : ℝ} (ha : a ≠ 0) (g : E → F) (k : ℕ) :
    dilate F ha (ofIntegrableWeighted g k μ) = ofIntegrableWeighted (fun x ↦ g (a • x)) k μ := by
  by_cases hg : Integrable (fun x ↦ ((1 + ‖x‖ ^ 2) ^ k)⁻¹ • g x) μ
  · have hga := hg.inv_one_add_norm_sq_pow_smul_comp_smul ha
    ext φ
    -- Substitute `x = a • y` in `∫ φ (a⁻¹ • x) • g x ∂μ`.
    have h := Measure.integral_comp_inv_smul μ (fun y ↦ φ y • g (a • y)) a
    simp only [smul_inv_smul₀ ha] at h
    rw [dilate_apply_apply, ofIntegrableWeighted_apply hg, ofIntegrableWeighted_apply hga]
    simp only [SchwartzMap.dilate_apply, h, Complex.coe_smul, smul_smul, abs_pow]
    rw [inv_mul_cancel₀ (pow_ne_zero _ (abs_ne_zero.mpr ha)), one_smul]
  · have hga := (integrable_inv_one_add_norm_sq_pow_smul_comp_smul_iff ha).not.mpr hg
    rw [ofIntegrableWeighted_of_not_integrable hg, ofIntegrableWeighted_of_not_integrable hga,
      map_zero]

end Dilation

end TemperedDistribution
