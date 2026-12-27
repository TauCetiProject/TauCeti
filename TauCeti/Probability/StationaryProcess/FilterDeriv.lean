/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Fourier.FourierTransform
public import TauCeti.Probability.StationaryProcess.SpectralMeasure
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Bochner.CharFun.Basic
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.FourierCharDeriv
import TauCeti.Analysis.Fourier.Interval
import TauCeti.Analysis.InnerProductSpace.Gram.Rigidity
import TauCeti.Analysis.Normed.Lp.Finsupp
import TauCeti.Analysis.Normed.Module.Dual.ClosedRangeCounterexample
import TauCeti.Analysis.PositiveDefinite.FourierAtom
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity

/-!
# Linear filters and mean-square derivatives of stationary processes

This file develops linear time-invariant filtering and mean-square differentiation for
continuous-time second-order stationary families `X : ℝ → E` in a complex inner product space,
reusing `TauCeti.IsInnerStationary`, `TauCeti.autocov`, and `TauCeti.spectralMeasure`.

## Main results

* **Linear time-invariant filters**: `TauCeti.IsInnerStationary.integrable_smul_sub`,
  `TauCeti.IsInnerStationary.isInnerStationary_filter`,
  `TauCeti.IsInnerStationary.continuous_filter`, `TauCeti.IsInnerStationary.inner_filter_right`,
  `TauCeti.IsInnerStationary.inner_filter_filter`, `TauCeti.IsInnerStationary.autocov_filter`,
  `TauCeti.IsInnerStationary.spectralMeasure_filter`, and
  `TauCeti.IsInnerStationary.filter_spectralMeasure`.
* **Mean-square differentiability**:
  `TauCeti.IsInnerStationary.integrable_sq_spectralMeasure_of_hasDerivAt`,
  `TauCeti.IsInnerStationary.integrable_sq_spectralMeasure_of_differentiableAt`,
  `TauCeti.IsInnerStationary.differentiable_of_integrable_sq_spectralMeasure`,
  `TauCeti.IsInnerStationary.differentiableAt_iff_integrable_sq_spectralMeasure`,
  `TauCeti.IsInnerStationary.differentiable_iff_integrable_sq_spectralMeasure`, and
  `TauCeti.IsInnerStationary.exists_hasDerivAt_iff`.
* **The derivative process**: `TauCeti.IsInnerStationary.inner_of_hasDerivAt_right`,
  `TauCeti.IsInnerStationary.inner_of_hasDerivAt`,
  `TauCeti.IsInnerStationary.norm_sq_of_hasDerivAt`,
  `TauCeti.IsInnerStationary.isInnerStationary_of_hasDerivAt`,
  `TauCeti.IsInnerStationary.autocov_of_hasDerivAt`,
  `TauCeti.IsInnerStationary.continuous_of_hasDerivAt`,
  `TauCeti.IsInnerStationary.spectralMeasure_of_hasDerivAt`, and
  `TauCeti.IsInnerStationary.spectralMeasure_deriv`.

## References

* G. Lindgren, *Lectures on Stationary Stochastic Processes*, Lund University, 2006, Lemma 2.3
  and Theorem 2:12 (pp. 46–47), Section 4.4.2 and Example 4:6 (pp. 101–105).
* B. Hajek, *Random Processes for Engineers*, Cambridge University Press, 2015, Section 8.1
  (eq. (8.10), p. 266) and Section 8.2 (p. 268).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Real Topology
open scoped ComplexConjugate ENNReal FourierTransform InnerProductSpace

namespace TauCeti

namespace IsInnerStationary

/-! ### Shared spectral and exponential helpers -/

private theorem hasDerivAt_cexp_two_pi (ξ t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ cexp (2 * π * ξ * u * I))
      (2 * π * ξ * I * cexp (2 * π * ξ * t * I)) t := by
  have hlin : HasDerivAt (fun u : ℝ ↦ 2 * (π : ℂ) * ξ * u * I) (2 * π * ξ * I) t := by
    simpa only [Complex.ofRealCLM_apply, ofReal_one, mul_one] using
      ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (2 * (π : ℂ) * ξ)).mul_const I
  simpa only [mul_comm (cexp _)] using hlin.cexp

private theorem conj_exp_mul_exp (ξ a b : ℝ) :
    conj (cexp (2 * π * ξ * a * I)) * cexp (2 * π * ξ * b * I) =
      cexp (2 * π * ξ * ((b - a : ℝ) : ℂ) * I) := by
  have h := exp_mul_conj_exp_inner (2 * π * ξ) b a
  simp only [RCLike.inner_apply', conj_trivial, ofReal_mul, ofReal_ofNat] at h
  simpa only [mul_comm (conj _), mul_assoc, mul_left_comm] using h

private theorem integrable_norm_fourier_sq (μ : Measure ℝ) [IsFiniteMeasure μ] (h : ℝ → ℂ) :
    Integrable (fun ξ : ℝ ↦ ‖𝓕 h ξ‖ ^ 2) μ := by
  by_cases hh : Integrable h
  · refine Integrable.of_bound (hh.continuous_fourier.norm.pow 2).aestronglyMeasurable
      ((∫ v, ‖h v‖) ^ 2) (ae_of_all _ fun ξ ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (Real.norm_fourier_le_integral_norm h ξ) 2)
  · simp only [Real.fourier_eq_zero_of_not_integrable hh, Pi.zero_apply, norm_zero,
      zero_pow two_ne_zero]
    exact integrable_zero _ _ _

private def rangeVal {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousConstSMul ℂ E] (X : ℝ → E) (u : ℝ) :
    (Submodule.span ℂ (Set.range X)).topologicalClosure :=
  ⟨X u, Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨u, rfl⟩)⟩

private theorem span_range_val_closure_eq_top {E : Type*} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousConstSMul ℂ E] (X : ℝ → E) :
    (Submodule.span ℂ (Set.range (rangeVal X))).topologicalClosure = ⊤ := by
  rw [← Submodule.dense_iff_topologicalClosure_eq_top]
  refine Subtype.dense_iff.mpr ?_
  rw [← Submodule.coe_subtype, ← Submodule.map_coe, Submodule.map_span, ← Set.range_comp]
  exact subset_rfl

section SeminormedHelpers

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℂ E] {X : ℝ → E}

private theorem continuousAt_zero_of_continuousAt (hX : IsInnerStationary ℂ X) {t₀ : ℝ}
    (hc : ContinuousAt X t₀) : ContinuousAt X 0 := by
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hshift : Tendsto (fun u ↦ t₀ + u) (𝓝 0) (𝓝 t₀) := by
    simpa only [add_zero] using (continuous_const_add t₀).tendsto 0
  refine ((tendsto_iff_norm_sub_tendsto_zero.mp hc).comp hshift).congr fun u ↦ ?_
  simp only [Function.comp_apply, hX.norm_sub_eq t₀ (t₀ + u), add_sub_cancel_left]

private theorem continuous_of_autocov_eq_integral (hX : IsInnerStationary ℂ X) {μ : Measure ℝ}
    {g : ℝ → ℂ} (hcov : ∀ τ, autocov X τ = ∫ ξ, g ξ * cexp (2 * π * ξ * τ * I) ∂μ) :
    Continuous X := by
  refine hX.continuous_of_continuousAt_zero (hX.continuousAt_autocov_zero_iff.mp ?_)
  rw [show autocov X = _ from funext hcov]
  by_cases hg : Integrable g μ
  · exact tendsto_integral_filter_of_dominated_convergence (fun ξ ↦ ‖g ξ‖)
      (Eventually.of_forall fun τ : ℝ ↦ hg.aestronglyMeasurable.mul
        (by fun_prop : Continuous fun ξ : ℝ ↦ cexp (2 * π * ξ * τ * I)).aestronglyMeasurable)
      (Eventually.of_forall fun τ ↦ ae_of_all _ fun ξ ↦ by
        rw [norm_mul, ← fourierAtom_neg_real, norm_fourierAtom, mul_one])
      hg.norm (ae_of_all _ fun ξ ↦ (by fun_prop : Continuous fun τ : ℝ ↦
        g ξ * cexp (2 * π * ξ * τ * I)).continuousAt.tendsto)
  · have hz (τ : ℝ) : ∫ ξ, g ξ * cexp (2 * π * ξ * τ * I) ∂μ = 0 :=
      integral_undef fun hint ↦ hg <|
        (hint.bdd_mul (f := fun ξ : ℝ ↦ cexp (2 * π * ξ * ((-τ : ℝ) : ℂ) * I)) (by fun_prop)
          (ae_of_all _ fun ξ ↦ by rw [← fourierAtom_neg_real, norm_fourierAtom])).congr
          (ae_of_all _ fun ξ ↦ by
            dsimp only; rw [mul_comm (cexp _), mul_assoc, ← Complex.exp_add]; simp)
    simpa only [hz] using continuousAt_const

private theorem spectralMeasure_eq_withDensity_of_autocov {μ : Measure ℝ} {f : ℝ → ℝ}
    (hf : Integrable f μ) (hnn : ∀ ξ, 0 ≤ f ξ)
    (hcov : ∀ τ, autocov X τ = ∫ ξ, (f ξ : ℂ) * cexp (2 * π * ξ * τ * I) ∂μ) :
    spectralMeasure X = μ.withDensity fun ξ ↦ ENNReal.ofReal (f ξ) := by
  have : IsFiniteMeasure (μ.withDensity fun ξ ↦ ENNReal.ofReal (f ξ)) :=
    isFiniteMeasure_withDensity_ofReal hf.hasFiniteIntegral
  refine (Measure.eq_spectralMeasure _ fun τ ↦ ?_).symm
  rw [hcov τ, TauCeti.MeasureTheory.integral_withDensity_ofReal
    hf.aestronglyMeasurable.aemeasurable (ae_of_all _ hnn)]
  simp only [Complex.real_smul]

private theorem spectralMeasure_eq_zero_of_not_continuousAt (hX : IsInnerStationary ℂ X)
    (hnc : ¬ ContinuousAt X 0) : spectralMeasure X = 0 := by
  rw [spectralMeasure_def]
  refine bochnerMeasure_eq_zero_of_not fun hcont ↦ hnc (hX.continuousAt_autocov_zero_iff.mp ?_)
  simpa only [Function.comp_def, neg_neg] using (hcont.left.comp continuous_neg).continuousAt

/-- If `X` is stationary and continuous at `0`, and `h : ℝ → ℂ` is integrable, then
`s ↦ h s • X (t - s)` is integrable for every `t`. -/
theorem integrable_smul_sub (hX : IsInnerStationary ℂ X) (hc : ContinuousAt X 0)
    {h : ℝ → ℂ} (hh : Integrable h) (t : ℝ) : Integrable (fun s ↦ h s • X (t - s)) :=
  (hh.norm.mul_const ‖X 0‖).mono_eNorm
    (continuous_smul.comp_aestronglyMeasurable
      (hh.aestronglyMeasurable.prodMk <|
        ((hX.continuous_of_continuousAt_zero hc).comp
          (continuous_sub_left t)).aestronglyMeasurable))
    (ae_of_all _ fun s ↦ by
      rw [← ofReal_norm, ← ofReal_norm, Real.norm_of_nonneg (by positivity), norm_smul,
        hX.norm_apply_eq (t - s)])

end SeminormedHelpers

/-! ### Linear time-invariant filters -/

section Filter

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {X Y : ℝ → E}

private theorem integrable_of_integrable_smul_sub (hX : IsInnerStationary ℂ X)
    (hc : ContinuousAt X 0) (h0 : X 0 ≠ 0) {h : ℝ → ℂ} {t : ℝ}
    (hint : Integrable (fun s ↦ h s • X (t - s))) : Integrable h := by
  have hmeas : AEStronglyMeasurable h volume :=
    (aestronglyMeasurable_const.mul (f := fun _ : ℝ ↦ (((‖X 0‖ ^ 2 : ℝ) : ℂ)⁻¹))
      (((hX.continuous_of_continuousAt_zero hc).comp
        (continuous_sub_left t)).aestronglyMeasurable.inner hint.aestronglyMeasurable)).congr
      (ae_of_all _ fun s ↦ by
        simp only [Pi.mul_apply, Function.comp_apply]
        rw [inner_smul_right, inner_self_eq_norm_sq_to_K, hX.norm_apply_eq (t - s),
          RCLike.ofReal_eq_complex_ofReal, ofReal_pow, mul_comm (h s), ← mul_assoc,
          inv_mul_cancel₀ (by positivity : ((‖X 0‖ : ℂ) ^ 2) ≠ 0), one_mul])
  refine (hint.norm.const_mul ‖X 0‖⁻¹).mono' hmeas (ae_of_all _ fun s ↦ le_of_eq ?_)
  rw [norm_smul, hX.norm_apply_eq (t - s), mul_comm ‖h s‖, ← mul_assoc,
    inv_mul_cancel₀ (norm_pos_iff.mpr h0).ne', one_mul]

private theorem integral_smul_sub_eq_zero_of_not_integrable (hX : IsInnerStationary ℂ X)
    (hc : ContinuousAt X 0) {h : ℝ → ℂ} (hh : ¬ Integrable h) (t : ℝ) :
    ∫ s, h s • X (t - s) = 0 := by
  by_cases h0 : X 0 = 0
  · simp [fun u ↦ norm_eq_zero.mp ((hX.norm_apply_eq u).trans (by simp [h0]))]
  · exact integral_undef fun hint ↦ hh (hX.integrable_of_integrable_smul_sub hc h0 hint)

/-- **Cross-covariance of a stationary family with a linear filter output.**
No integrability assumption on `h` is required. -/
theorem inner_filter_right [CompleteSpace E] (hX : IsInnerStationary ℂ X)
    (hc : ContinuousAt X 0) (h : ℝ → ℂ) (s t : ℝ) :
    ⟪X s, ∫ u, h u • X (t - u)⟫_ℂ =
      ∫ ξ, 𝓕 h ξ * cexp (2 * π * ξ * (t - s) * I) ∂(spectralMeasure X) := by
  by_cases hh : Integrable h
  swap
  · simp [hX.integral_smul_sub_eq_zero_of_not_integrable hc hh,
      Real.fourier_eq_zero_of_not_integrable hh]
  rw [← integral_inner (hX.integrable_smul_sub hc hh t)]
  simp_rw [inner_smul_right, hX.inner_eq_autocov, hX.autocov_eq_integral_spectralMeasure hc,
    ← integral_const_mul]
  rw [integral_integral_swap ((hh.norm.mul_prod (integrable_const (1 : ℝ))).mono'
    (hh.aestronglyMeasurable.comp_fst.mul (by fun_prop : Continuous fun p : ℝ × ℝ ↦
      cexp (2 * π * p.snd * ((t - p.fst - s : ℝ) : ℂ) * I)).aestronglyMeasurable)
    (ae_of_all _ fun p ↦ by
      simp only [Function.uncurry, norm_mul, ← fourierAtom_neg_real, norm_fourierAtom, mul_one,
        le_refl]))]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  simp_rw [show ∀ u : ℝ, cexp (2 * π * ξ * ((t - u - s : ℝ) : ℂ) * I) =
      cexp (((-2 * π * u * ξ : ℝ) : ℂ) * I) * cexp (2 * π * ξ * (t - s) * I) from fun u ↦ by
        rw [← Complex.exp_add]; congr 1; push_cast; ring,
    ← mul_assoc, integral_mul_const, Real.fourier_real_eq_integral_exp_smul, smul_eq_mul,
    mul_comm (h _)]

/-- **Cross-covariance of two linear filter outputs.**
No integrability assumption on `h₁` or `h₂` is needed. -/
theorem inner_filter_filter [CompleteSpace E] (hX : IsInnerStationary ℂ X)
    (hc : ContinuousAt X 0) (h₁ h₂ : ℝ → ℂ) (s t : ℝ) :
    ⟪∫ u, h₁ u • X (s - u), ∫ v, h₂ v • X (t - v)⟫_ℂ =
      ∫ ξ, conj (𝓕 h₁ ξ) * 𝓕 h₂ ξ * cexp (2 * π * ξ * (t - s) * I) ∂(spectralMeasure X) := by
  by_cases hh₁ : Integrable h₁
  swap
  · simp [hX.integral_smul_sub_eq_zero_of_not_integrable hc hh₁,
      Real.fourier_eq_zero_of_not_integrable hh₁]
  by_cases hh₂ : Integrable h₂
  swap
  · simp [hX.integral_smul_sub_eq_zero_of_not_integrable hc hh₂,
      Real.fourier_eq_zero_of_not_integrable hh₂]
  rw [← integral_inner_left (hX.integrable_smul_sub hc hh₁ s)]
  simp_rw [inner_smul_left, hX.inner_filter_right hc h₂, ← integral_const_mul]
  have hF₂ : Continuous (𝓕 h₂) := hh₂.continuous_fourier
  rw [integral_integral_swap ((hh₁.norm.mul_prod (integrable_const (∫ v, ‖h₂ v‖))).mono'
    (hh₁.aestronglyMeasurable.star.comp_fst.mul (by fun_prop : Continuous fun p : ℝ × ℝ ↦
      𝓕 h₂ p.snd * cexp (2 * π * p.snd * (t - (s - p.fst : ℝ)) * I)).aestronglyMeasurable)
    (ae_of_all _ fun p ↦ by
      have hnorm : ‖cexp (2 * π * p.snd * (t - (s - p.fst : ℝ)) * I)‖ = 1 := by
        rw [← ofReal_sub, ← fourierAtom_neg_real, norm_fourierAtom]
      simp only [Function.uncurry, norm_mul, Complex.norm_conj, hnorm, mul_one]
      exact mul_le_mul_of_nonneg_left
        (Real.norm_fourier_le_integral_norm h₂ p.snd) (norm_nonneg _)))]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  have hconj : conj (𝓕 h₁ ξ) = ∫ u : ℝ, conj (h₁ u) * cexp (2 * π * ξ * u * I) := by
    rw [← neg_neg ξ, ← Real.fourier_star_apply, Real.fourier_real_eq_integral_exp_smul]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    simp only [Pi.star_apply, starRingEnd_apply, smul_eq_mul, mul_comm (cexp _)]
    congr 2; push_cast; ring
  simp_rw [show ∀ u : ℝ, conj (h₁ u) * (𝓕 h₂ ξ * cexp (2 * π * ξ * (t - (s - u : ℝ)) * I)) =
      (conj (h₁ u) * cexp (2 * π * ξ * u * I)) * (𝓕 h₂ ξ * cexp (2 * π * ξ * (t - s) * I)) from
      fun u ↦ by
        rw [show cexp (2 * π * ξ * (t - (s - u : ℝ)) * I) =
          cexp (2 * π * ξ * u * I) * cexp (2 * π * ξ * (t - s) * I) by
          rw [← Complex.exp_add]; congr 1; push_cast; ring]; ring,
    integral_mul_const, ← hconj, mul_assoc]

private def shiftIsometry [CompleteSpace E] (hX : IsInnerStationary ℂ X) (τ : ℝ) :
    (Submodule.span ℂ (Set.range X)).topologicalClosure →ₗᵢ[ℂ]
      (Submodule.span ℂ (Set.range X)).topologicalClosure :=
  linearIsometryOfInnerEq (span_range_val_closure_eq_top X) (w := fun u ↦ rangeVal X (u + τ))
    fun u v ↦ by
      change ⟪X u, X v⟫_ℂ = ⟪X (u + τ), X (v + τ)⟫_ℂ
      rw [hX.inner_eq_autocov, hX.inner_eq_autocov, add_sub_add_right_eq_sub]

private theorem shiftIsometry_apply [CompleteSpace E] (hX : IsInnerStationary ℂ X) (τ u : ℝ) :
    hX.shiftIsometry τ (rangeVal X u) = rangeVal X (u + τ) := by
  rw [shiftIsometry]; exact linearIsometryOfInnerEq_apply _ _ u

private theorem shiftIsometry_comp [CompleteSpace E] (hX : IsInnerStationary ℂ X) (s r : ℝ) :
    (hX.shiftIsometry s).comp (hX.shiftIsometry r) = hX.shiftIsometry (s + r) := by
  conv_rhs => rw [shiftIsometry]
  refine eq_linearIsometryOfInnerEq _ _ fun u ↦ ?_
  simp only [LinearIsometry.coe_comp, Function.comp_apply, hX.shiftIsometry_apply]
  rw [show u + r + s = u + (s + r) by ring]

private theorem shiftIsometry_zero [CompleteSpace E] (hX : IsInnerStationary ℂ X) :
    hX.shiftIsometry 0 = LinearIsometry.id := by
  rw [shiftIsometry]; exact (eq_linearIsometryOfInnerEq _ _ fun u ↦ by simp).symm

private theorem filter_eq_shiftIsometry [CompleteSpace E] (hX : IsInnerStationary ℂ X)
    (h : ℝ → ℂ) (t : ℝ) :
    ∫ s, h s • X (t - s) = (Submodule.span ℂ (Set.range X)).topologicalClosure.subtypeₗᵢ
      (hX.shiftIsometry t (∫ s, h s • rangeVal X (-s))) := by
  let M := (Submodule.span ℂ (Set.range X)).topologicalClosure
  change _ = (M.subtypeₗᵢ.comp (hX.shiftIsometry t)) (∫ s, h s • rangeVal X (-s))
  rw [← (M.subtypeₗᵢ.comp (hX.shiftIsometry t)).integral_comp_comm
    (φ := fun s ↦ h s • rangeVal X (-s)) (μ := volume)]
  exact integral_congr_ae (ae_of_all _ fun s ↦ by
    simp only [map_smul, LinearIsometry.coe_comp, Function.comp_apply, Submodule.coe_subtypeₗᵢ,
      Submodule.subtype_apply]
    rw [hX.shiftIsometry_apply]; simp only [rangeVal, neg_add_eq_sub])

/-- **Filtering preserves stationarity.** No completeness, continuity, or integrability is
required. -/
theorem isInnerStationary_filter (hX : IsInnerStationary ℂ X) (h : ℝ → ℂ) :
    IsInnerStationary ℂ fun t ↦ ∫ s, h s • X (t - s) := by
  by_cases hE : CompleteSpace E
  · let M := (Submodule.span ℂ (Set.range X)).topologicalClosure
    let v₀ : M := ∫ s, h s • rangeVal X (-s)
    refine isInnerStationary_iff.mpr fun s t ↦ ?_
    rw [hX.filter_eq_shiftIsometry h s, hX.filter_eq_shiftIsometry h t,
      hX.filter_eq_shiftIsometry h 0, hX.filter_eq_shiftIsometry h (t - s),
      M.subtypeₗᵢ.inner_map_map, M.subtypeₗᵢ.inner_map_map, hX.shiftIsometry_zero,
      LinearIsometry.id_apply,
      show hX.shiftIsometry t v₀ = hX.shiftIsometry s (hX.shiftIsometry (t - s) v₀) by
        change hX.shiftIsometry t v₀ = ((hX.shiftIsometry s).comp (hX.shiftIsometry (t - s))) v₀
        rw [hX.shiftIsometry_comp, add_sub_cancel],
      (hX.shiftIsometry s).inner_map_map]
  · exact isInnerStationary_iff.mpr fun _ _ ↦ by simp [integral_of_not_completeSpace hE]

/-- The autocovariance of a filtered stationary family at lag `τ` is the inverse Fourier integral
`∫ ξ, ‖𝓕 h ξ‖² * exp (2πiξτ) dμ(ξ)` of `‖𝓕 h‖² dμ`. -/
theorem autocov_filter [CompleteSpace E] (hX : IsInnerStationary ℂ X) (hc : ContinuousAt X 0)
    (h : ℝ → ℂ) (τ : ℝ) :
    autocov (fun t ↦ ∫ s, h s • X (t - s)) τ =
      ∫ ξ, ((‖𝓕 h ξ‖ ^ 2 : ℝ) : ℂ) * cexp (2 * π * ξ * τ * I) ∂(spectralMeasure X) := by
  rw [autocov_def, hX.inner_filter_filter hc h h 0 τ]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  dsimp only
  rw [ofReal_zero, sub_zero, mul_comm (conj (𝓕 h ξ)), Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- **Filtering preserves continuity.** For `X` stationary and continuous at `0`, and any
`h : ℝ → ℂ`, `t ↦ ∫ s, h s • X (t - s)` is continuous. -/
theorem continuous_filter (hX : IsInnerStationary ℂ X) (hc : ContinuousAt X 0) (h : ℝ → ℂ) :
    Continuous fun t ↦ ∫ s, h s • X (t - s) := by
  by_cases hE : CompleteSpace E
  · exact (hX.isInnerStationary_filter h).continuous_of_autocov_eq_integral (hX.autocov_filter hc h)
  · simp only [integral_of_not_completeSpace hE]; exact continuous_const

private theorem continuousAt_zero_of_memLp_smul (hX : IsInnerStationary ℂ X) {φ : ℝ → ℂ}
    (hφ : MemLp φ 2 volume) (hφ0 : ¬ φ =ᵐ[volume] 0)
    (hg : AEStronglyMeasurable (fun s ↦ φ s • X (-s)) volume) : ContinuousAt X 0 := by
  have hmem : MemLp (fun s ↦ φ s • X (-s)) 2 volume :=
    (hφ.norm.const_mul ‖X 0‖).mono' hg (ae_of_all _ fun s ↦ by
      rw [norm_smul, hX.norm_apply_eq, mul_comm])
  let u : Lp E 2 volume := hmem.toLp _
  let v : Lp ℂ 2 volume := hφ.toLp _
  let T : ℝ → C(ℝ, ℝ) := fun t ↦ ⟨fun s ↦ s - t, continuous_sub_right t⟩
  have hT : Continuous T :=
    ContinuousMap.continuous_of_continuous_uncurry T (continuous_snd.sub continuous_fst)
  let hmp (t : ℝ) : MeasurePreserving (T t) volume volume := measurePreserving_sub_right volume t
  let cu (t : ℝ) : ℂ := ⟪u, Lp.compMeasurePreserving (T t) (hmp t) u⟫_ℂ
  let cv (t : ℝ) : ℂ := ⟪v, Lp.compMeasurePreserving (T t) (hmp t) v⟫_ℂ
  have hcu : Continuous cu := continuous_const.inner
    (continuous_const.compMeasurePreservingLp hT hmp ENNReal.ofNat_ne_top)
  have hcv : Continuous cv := continuous_const.inner
    (continuous_const.compMeasurePreservingLp hT hmp ENNReal.ofNat_ne_top)
  have hprod (t : ℝ) : cu t = cv t * autocov X t := by
    dsimp only [cu, cv]; rw [L2.inner_def, L2.inner_def, ← integral_mul_const]
    refine integral_congr_ae ?_
    filter_upwards [hmem.coeFn_toLp, Lp.coeFn_compMeasurePreserving u (hmp t),
      (hmp t).quasiMeasurePreserving.ae hmem.coeFn_toLp, hφ.coeFn_toLp,
      Lp.coeFn_compMeasurePreserving v (hmp t),
      (hmp t).quasiMeasurePreserving.ae hφ.coeFn_toLp] with s hu₁ hu₂ hu₃ hv₁ hv₂ hv₃
    rw [hu₁, hu₂, Function.comp_apply, hu₃, hv₁, hv₂, Function.comp_apply, hv₃]
    simp [T, inner_smul_left, inner_smul_right, hX.inner_eq_autocov, sub_neg_eq_add, mul_assoc]
  have hv0 : cv 0 ≠ 0 := by
    have heq : Lp.compMeasurePreserving (T 0) (hmp 0) v = v :=
      Lp.ext <| (Lp.coeFn_compMeasurePreserving v _).trans (ae_of_all _ fun s ↦ by simp [T])
    intro hvz
    rw [show cv 0 = ⟪v, v⟫_ℂ by simp only [cv, heq], inner_self_eq_zero] at hvz
    exact hφ0 <| hφ.coeFn_toLp.symm.trans <| by
      change (v : ℝ → ℂ) =ᵐ[volume] 0; rw [hvz]; exact Lp.coeFn_zero ℂ 2 volume
  refine hX.continuousAt_autocov_zero_iff.mp ((hcu.continuousAt.div hcv.continuousAt hv0).congr ?_)
  filter_upwards [hcv.continuousAt.eventually_ne hv0] with t ht
  dsimp only [Pi.div_apply]; rw [hprod t, mul_div_cancel_left₀ _ ht]

private theorem inner_filter_shift (hX : IsInnerStationary ℂ X) (h : ℝ → ℂ) (r s : ℝ) :
    ⟪∫ u, h u • X (r - s - u), X (-s)⟫_ℂ = ⟪∫ u, h u • X (r - u), X 0⟫_ℂ := by
  by_cases hE : CompleteSpace E
  · let M := (Submodule.span ℂ (Set.range X)).topologicalClosure
    let v₀ : M := ∫ u, h u • rangeVal X (-u)
    rw [hX.filter_eq_shiftIsometry h (r - s), hX.filter_eq_shiftIsometry h r]
    change ⟪M.subtypeₗᵢ (hX.shiftIsometry (r - s) v₀), M.subtypeₗᵢ (rangeVal X (-s))⟫_ℂ =
      ⟪M.subtypeₗᵢ (hX.shiftIsometry r v₀), M.subtypeₗᵢ (rangeVal X 0)⟫_ℂ
    rw [M.subtypeₗᵢ.inner_map_map, M.subtypeₗᵢ.inner_map_map,
      ← (hX.shiftIsometry s).inner_map_map, hX.shiftIsometry_apply, neg_add_cancel,
      show hX.shiftIsometry s (hX.shiftIsometry (r - s) v₀) = hX.shiftIsometry r v₀ by
        change ((hX.shiftIsometry s).comp (hX.shiftIsometry (r - s))) v₀ = _
        rw [hX.shiftIsometry_comp, add_sub_cancel]]
  · simp [integral_of_not_completeSpace hE]

private theorem integrable_of_continuousAt_filter (hX : IsInnerStationary ℂ X) {h : ℝ → ℂ}
    (hcY : ContinuousAt (fun t ↦ ∫ s, h s • X (t - s)) 0) (hne : ∫ s, h s • X (-s) ≠ 0) :
    Integrable h := by
  have : CompleteSpace E := by by_contra hE; exact hne (integral_of_not_completeSpace hE)
  let Y : ℝ → E := fun t ↦ ∫ s, h s • X (t - s)
  have hY0 : Y 0 = ∫ s, h s • X (-s) := by simp [Y]
  have hYc : Continuous Y := (hX.isInnerStationary_filter h).continuous_of_continuousAt_zero hcY
  have hf : Integrable (fun s ↦ h s • X (-s)) := Integrable.of_integral_ne_zero hne
  have hex : ∃ r : ℝ, ⟪Y r, X 0⟫_ℂ ≠ 0 := by
    by_contra hall; push Not at hall
    have h0 : ⟪Y 0, Y 0⟫_ℂ = 0 := by
      conv_rhs => rw [← integral_zero (μ := volume) (α := ℝ) (G := ℂ)]
      rw [hY0, ← integral_inner hf]
      exact integral_congr_ae (ae_of_all _ fun s ↦ by
        dsimp only; rw [inner_smul_right, ← hY0,
          show ⟪Y 0, X (-s)⟫_ℂ = ⟪Y s, X 0⟫_ℂ by simpa [Y] using hX.inner_filter_shift h s s,
          hall s, mul_zero])
    exact hne (hY0 ▸ inner_self_eq_zero.mp h0)
  obtain ⟨r, hr⟩ := hex
  have hX0 : ‖X 0‖ ≠ 0 := fun h0 ↦ hr (by rw [norm_eq_zero.mp h0, inner_zero_right])
  have hh_meas : AEStronglyMeasurable h volume :=
    (aestronglyMeasurable_const.mul (f := fun _ : ℝ ↦ (⟪Y r, X 0⟫_ℂ)⁻¹)
      ((hYc.comp (continuous_sub_left r)).aestronglyMeasurable.inner
        hf.aestronglyMeasurable)).congr (ae_of_all _ fun s ↦ by
          simp only [Pi.mul_apply, Function.comp_apply, inner_smul_right,
            show ⟪Y (r - s), X (-s)⟫_ℂ = ⟪Y r, X 0⟫_ℂ from hX.inner_filter_shift h r s]
          rw [mul_comm (h s), ← mul_assoc, inv_mul_cancel₀ hr, one_mul])
  exact (hf.norm.const_mul ‖X 0‖⁻¹).mono' hh_meas (ae_of_all _ fun s ↦ by
    rw [norm_smul, hX.norm_apply_eq (-s), mul_comm ‖h s‖, ← mul_assoc,
      inv_mul_cancel₀ hX0, one_mul])

private theorem continuousAt_zero_of_continuousAt_filter (hX : IsInnerStationary ℂ X) {h : ℝ → ℂ}
    (hcY : ContinuousAt (fun t ↦ ∫ s, h s • X (t - s)) 0) (hne : ∫ s, h s • X (-s) ≠ 0) :
    ContinuousAt X 0 := by
  have hf : Integrable (fun s ↦ h s • X (-s)) := Integrable.of_integral_ne_zero hne
  have hh_int : Integrable h := hX.integrable_of_continuousAt_filter hcY hne
  let w : ℝ → ℂ := fun s ↦ (((1 + ‖h s‖)⁻¹ : ℝ) : ℂ)
  have hw_meas : AEStronglyMeasurable w volume :=
    ((Complex.continuous_ofReal.comp (((continuous_const (y := (1 : ℝ))).add continuous_abs).inv₀
      fun x ↦ (by positivity : (0 : ℝ) < 1 + |x|).ne')).comp_aestronglyMeasurable
        hh_int.aestronglyMeasurable.norm).congr (ae_of_all _ fun s ↦ by simp [w])
  have hφ : MemLp (fun s ↦ w s * h s) 2 volume :=
    (memLp_two_iff_integrable_sq_norm (hw_meas.mul hh_int.aestronglyMeasurable)).mpr <|
      hh_int.norm.mono' ((hw_meas.mul hh_int.aestronglyMeasurable).norm.pow 2)
        (ae_of_all _ fun s ↦ by
          have hpos : 0 < 1 + ‖h s‖ := by positivity
          have hnorm : ‖w s * h s‖ = ‖h s‖ / (1 + ‖h s‖) := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_eq_inv_mul]
          dsimp only [Pi.mul_apply]
          rw [Real.norm_of_nonneg (sq_nonneg _), hnorm, div_pow, div_le_iff₀ (by positivity)]
          nlinarith [norm_nonneg (h s)])
  have hφ0 : ¬ (fun s ↦ w s * h s) =ᵐ[volume] 0 := fun hz ↦ hne <| integral_eq_zero_of_ae <|
    hz.mono fun s hs ↦ by
      have hwne : w s ≠ 0 := by
        simp only [w, ne_eq, ofReal_eq_zero, inv_eq_zero]; positivity
      simp only [Pi.zero_apply, mul_eq_zero, hwne, false_or] at hs; simp [hs]
  exact hX.continuousAt_zero_of_memLp_smul hφ hφ0 <|
    (hw_meas.smul hf.aestronglyMeasurable).congr (ae_of_all _ fun s ↦ by simp [mul_smul])

/-- **Spectral measure of a filtered stationary family.** Filtering by `h` multiplies the spectral
measure by `‖𝓕 h ξ‖²`. Neither continuity of `X` nor integrability of `h` is required. -/
theorem spectralMeasure_filter [CompleteSpace E] (hX : IsInnerStationary ℂ X) (h : ℝ → ℂ) :
    spectralMeasure (fun t ↦ ∫ s, h s • X (t - s)) =
      (spectralMeasure X).withDensity fun ξ ↦ ENNReal.ofReal (‖𝓕 h ξ‖ ^ 2) := by
  by_cases hc : ContinuousAt X 0
  · exact spectralMeasure_eq_withDensity_of_autocov
      (integrable_norm_fourier_sq (spectralMeasure X) h)
      (fun _ ↦ sq_nonneg _) (hX.autocov_filter hc h)
  · rw [hX.spectralMeasure_eq_zero_of_not_continuousAt hc, withDensity_zero_left]
    by_cases hcY : ContinuousAt (fun t ↦ ∫ s, h s • X (t - s)) 0
    · have h0 : ∫ s, h s • X (-s) = 0 := by
        by_contra hne; exact hc (hX.continuousAt_zero_of_continuousAt_filter hcY hne)
      have hY0 : (fun t ↦ ∫ s, h s • X (t - s)) = 0 := funext fun t ↦
        norm_eq_zero.mp <| ((hX.isInnerStationary_filter h).norm_apply_eq t).trans <| by
          simp only [zero_sub, h0, norm_zero]
      rw [hY0]
      exact (Measure.eq_spectralMeasure 0 fun τ ↦ by simp [autocov_def]).symm
    · exact (hX.isInnerStationary_filter h).spectralMeasure_eq_zero_of_not_continuousAt hcY

/-- **Linear time-invariant filter theorem.** For `E` complete, `X` stationary and continuous at
`0`, and `Y t = ∫ s, h s • X (t - s)`, `Y` is stationary and continuous with spectral measure
`‖𝓕 h ξ‖² dμ(ξ)` and cross-covariance `∫ 𝓕 h ξ * exp (2πiξ(t - s)) dμ(ξ)`. -/
theorem filter_spectralMeasure [CompleteSpace E] (hX : IsInnerStationary ℂ X)
    (hc : ContinuousAt X 0) {h : ℝ → ℂ} (hY : ∀ t, Y t = ∫ s, h s • X (t - s)) :
    IsInnerStationary ℂ Y ∧ Continuous Y ∧
      spectralMeasure Y =
        (spectralMeasure X).withDensity (fun ξ ↦ ENNReal.ofReal (‖𝓕 h ξ‖ ^ 2)) ∧
      ∀ s t : ℝ, ⟪X s, Y t⟫_ℂ =
        ∫ ξ, 𝓕 h ξ * cexp (2 * π * ξ * (t - s) * I) ∂(spectralMeasure X) := by
  obtain rfl : Y = fun t ↦ ∫ s, h s • X (t - s) := funext hY
  exact ⟨hX.isInnerStationary_filter h, hX.continuous_filter hc h,
    hX.spectralMeasure_filter h, hX.inner_filter_right hc h⟩

end Filter

/-! ### Mean-square differentiability and the derivative process -/

section ExpSlope

private def expSlope (ξ t h : ℝ) : ℂ :=
  (h : ℂ)⁻¹ * (cexp (2 * π * ξ * (t + h) * I) - cexp (2 * π * ξ * t * I))

private theorem norm_expSlope_le (ξ t h : ℝ) : ‖expSlope ξ t h‖ ≤ 2 * π * |ξ| := by
  rcases eq_or_ne h 0 with rfl | hh
  · simp only [expSlope, ofReal_zero, inv_zero, zero_mul, norm_zero]; positivity
  rw [expSlope, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, ← ofReal_add,
    ← fourierAtom_neg_real, ← fourierAtom_neg_real, fourierAtom_neg_eq_fourierChar,
    fourierAtom_neg_eq_fourierChar]
  refine (mul_le_mul_of_nonneg_left (Real.norm_fourierChar_sub_fourierChar_le _ _)
    (inv_nonneg.mpr (abs_nonneg h))).trans_eq ?_
  simp only [Real.inner_apply, ← mul_sub, add_sub_cancel_left, abs_mul]
  have hne : |h| ≠ 0 := abs_ne_zero.mpr hh
  field_simp

private theorem norm_expSlope_le_two_div (ξ t h : ℝ) : ‖expSlope ξ t h‖ ≤ 2 / |h| := by
  rcases eq_or_ne h 0 with rfl | _
  · simp [expSlope]
  rw [expSlope, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans_eq ?_) (inv_nonneg.mpr (abs_nonneg h))
  rw [← ofReal_add, ← fourierAtom_neg_real, ← fourierAtom_neg_real, norm_fourierAtom,
    norm_fourierAtom]
  norm_num

private theorem tendsto_expSlope (ξ t : ℝ) :
    Tendsto (expSlope ξ t) (𝓝[≠] 0) (𝓝 (2 * π * ξ * I * cexp (2 * π * ξ * t * I))) :=
  (hasDerivAt_cexp_two_pi ξ t).tendsto_slope_zero.congr fun h ↦ by
    simp only [expSlope, Complex.real_smul, ofReal_inv, ofReal_add]

private theorem integrable_conj_expSlope_mul (μ : Measure ℝ) [IsFiniteMeasure μ] (t a b : ℝ) :
    Integrable (fun ξ ↦ conj (expSlope ξ t a) * expSlope ξ t b) μ :=
  Integrable.of_bound
    (by unfold expSlope; fun_prop : Continuous fun ξ ↦
      conj (expSlope ξ t a) * expSlope ξ t b).aestronglyMeasurable
    ((2 / |a|) * (2 / |b|)) (ae_of_all _ fun ξ ↦ by
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul (norm_expSlope_le_two_div ξ t a) (norm_expSlope_le_two_div ξ t b)
        (norm_nonneg _) (by positivity))

private theorem tendsto_integral_norm_expSlope_sub_sq {μ : Measure ℝ}
    (hsq : Integrable (fun ξ : ℝ ↦ ξ ^ 2) μ) (t : ℝ) :
    Tendsto (fun p : ℝ × ℝ ↦ ∫ ξ, ‖expSlope ξ t p.fst - expSlope ξ t p.snd‖ ^ 2 ∂μ)
      ((𝓝[≠] (0 : ℝ)) ×ˢ (𝓝[≠] (0 : ℝ))) (𝓝 0) := by
  conv_rhs => rw [show (0 : ℝ) = ∫ _ξ, (0 : ℝ) ∂μ by simp]
  refine tendsto_integral_filter_of_dominated_convergence (fun ξ ↦ 16 * π ^ 2 * ξ ^ 2)
    (Eventually.of_forall fun p ↦ (by unfold expSlope; fun_prop : Continuous fun ξ ↦
      ‖expSlope ξ t p.fst - expSlope ξ t p.snd‖ ^ 2).aestronglyMeasurable)
    (Eventually.of_forall fun p ↦ ae_of_all _ fun ξ ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have htri : ‖expSlope ξ t p.fst - expSlope ξ t p.snd‖ ≤ 4 * π * |ξ| :=
        (norm_sub_le _ _).trans ((add_le_add (norm_expSlope_le ξ t p.fst)
          (norm_expSlope_le ξ t p.snd)).trans_eq (by ring))
      exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans_eq
        (by rw [mul_pow, mul_pow, sq_abs]; ring))
    (hsq.const_mul (16 * π ^ 2)) (ae_of_all _ fun ξ ↦ by
      simpa only [Function.comp_apply, sub_self, norm_zero, zero_pow two_ne_zero] using
        ((((tendsto_expSlope ξ t).comp (tendsto_fst (f := 𝓝[≠] (0 : ℝ)) (g := 𝓝[≠] (0 : ℝ)))).sub
          ((tendsto_expSlope ξ t).comp
            (tendsto_snd (f := 𝓝[≠] (0 : ℝ)) (g := 𝓝[≠] (0 : ℝ))))).norm).pow 2)

end ExpSlope

section DerivSeminormed

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℂ E] {X : ℝ → E}

private theorem inner_slope_slope_eq_integral (hX : IsInnerStationary ℂ X) (hc : ContinuousAt X 0)
    (s t h₁ h₂ : ℝ) :
    ⟪h₁⁻¹ • (X (s + h₁) - X s), h₂⁻¹ • (X (t + h₂) - X t)⟫_ℂ =
      ∫ ξ, conj (expSlope ξ s h₁) * expSlope ξ t h₂ ∂(spectralMeasure X) := by
  have hi (τ : ℝ) : Integrable (fun ξ : ℝ ↦ cexp (2 * π * ξ * τ * I)) (spectralMeasure X) :=
    (integrable_fourierAtom (spectralMeasure X) (-τ)).congr
      (ae_of_all _ fun ξ ↦ fourierAtom_neg_real τ ξ)
  have hsub (u v : ℝ) : Integrable (fun ξ : ℝ ↦ cexp (2 * π * ξ * u * I) -
      cexp (2 * π * ξ * v * I)) (spectralMeasure X) := (hi u).sub (hi v)
  rw [← Complex.coe_smul h₁⁻¹, ← Complex.coe_smul h₂⁻¹, inner_smul_left, inner_smul_right,
    inner_sub_left, inner_sub_right, inner_sub_right]
  simp_rw [hX.inner_eq_autocov, hX.autocov_eq_integral_spectralMeasure hc]
  rw [← integral_sub (hi _) (hi _), ← integral_sub (hi _) (hi _),
    ← integral_sub (hsub _ _) (hsub _ _), ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  dsimp only [expSlope]
  rw [map_mul, map_sub, ofReal_inv, map_inv₀, conj_ofReal, ofReal_inv, ← ofReal_add, ← ofReal_add]
  simp only [← conj_exp_mul_exp ξ (s + h₁), ← conj_exp_mul_exp ξ s]; ring

private theorem inner_left_slope_eq_integral (hX : IsInnerStationary ℂ X) (hc : ContinuousAt X 0)
    (s t h : ℝ) :
    ⟪X s, h⁻¹ • (X (t + h) - X t)⟫_ℂ =
      ∫ ξ, conj (cexp (2 * π * ξ * s * I)) * expSlope ξ t h ∂(spectralMeasure X) := by
  have hi (τ : ℝ) : Integrable (fun ξ : ℝ ↦ cexp (2 * π * ξ * τ * I)) (spectralMeasure X) :=
    (integrable_fourierAtom (spectralMeasure X) (-τ)).congr
      (ae_of_all _ fun ξ ↦ fourierAtom_neg_real τ ξ)
  rw [← Complex.coe_smul h⁻¹, inner_smul_right, inner_sub_right, hX.inner_eq_autocov,
    hX.inner_eq_autocov, hX.autocov_eq_integral_spectralMeasure hc,
    hX.autocov_eq_integral_spectralMeasure hc, ← integral_sub (hi _) (hi _), ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  dsimp only [expSlope]
  rw [ofReal_inv, ← ofReal_add, ← conj_exp_mul_exp ξ s (t + h), ← conj_exp_mul_exp ξ s t]; ring

private theorem norm_slope_sub_slope_sq_eq_integral (hX : IsInnerStationary ℂ X)
    (hc : ContinuousAt X 0) (t h₁ h₂ : ℝ) :
    ‖h₁⁻¹ • (X (t + h₁) - X t) - h₂⁻¹ • (X (t + h₂) - X t)‖ ^ 2 =
      ∫ ξ, ‖expSlope ξ t h₁ - expSlope ξ t h₂‖ ^ 2 ∂(spectralMeasure X) := by
  have hi (a b : ℝ) := integrable_conj_expSlope_mul (spectralMeasure X) t a b
  have hsub (a : ℝ) : Integrable (fun ξ ↦ conj (expSlope ξ t a) * expSlope ξ t h₁ -
      conj (expSlope ξ t a) * expSlope ξ t h₂) (spectralMeasure X) := (hi a h₁).sub (hi a h₂)
  have hinner : (‖h₁⁻¹ • (X (t + h₁) - X t) - h₂⁻¹ • (X (t + h₂) - X t)‖ : ℂ) ^ 2 =
      ∫ ξ, ((‖expSlope ξ t h₁ - expSlope ξ t h₂‖ ^ 2 : ℝ) : ℂ) ∂(spectralMeasure X) := by
    rw [← RCLike.ofReal_eq_complex_ofReal, ← inner_self_eq_norm_sq_to_K, inner_sub_left,
      inner_sub_right, inner_sub_right, hX.inner_slope_slope_eq_integral hc,
      hX.inner_slope_slope_eq_integral hc, hX.inner_slope_slope_eq_integral hc,
      hX.inner_slope_slope_eq_integral hc, ← integral_sub (hi h₁ h₁) (hi h₁ h₂),
      ← integral_sub (hi h₂ h₁) (hi h₂ h₂), ← integral_sub (hsub h₁) (hsub h₂)]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    dsimp only
    rw [show conj (expSlope ξ t h₁) * expSlope ξ t h₁ - conj (expSlope ξ t h₁) * expSlope ξ t h₂ -
        (conj (expSlope ξ t h₂) * expSlope ξ t h₁ - conj (expSlope ξ t h₂) * expSlope ξ t h₂) =
        (expSlope ξ t h₁ - expSlope ξ t h₂) * conj (expSlope ξ t h₁ - expSlope ξ t h₂) by
        rw [map_sub]; ring, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rfl
  simp_rw [← RCLike.ofReal_eq_complex_ofReal] at hinner
  rw [integral_ofReal, ← RCLike.ofReal_pow] at hinner; exact RCLike.ofReal_injective hinner

private theorem lintegral_norm_expSlope_sq (hX : IsInnerStationary ℂ X) (hc : ContinuousAt X 0)
    (t h : ℝ) :
    ∫⁻ ξ, ENNReal.ofReal (‖expSlope ξ t h‖ ^ 2) ∂(spectralMeasure X) =
      ENNReal.ofReal (‖h⁻¹ • (X (t + h) - X t)‖ ^ 2) := by
  have hint : Integrable (fun ξ ↦ ‖expSlope ξ t h‖ ^ 2) (spectralMeasure X) :=
    Integrable.of_bound
      (by unfold expSlope; fun_prop : Continuous fun ξ ↦ ‖expSlope ξ t h‖ ^ 2).aestronglyMeasurable
      ((2 / |h|) ^ 2) (ae_of_all _ fun ξ ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_expSlope_le_two_div ξ t h) 2)
  have hsq : ‖h⁻¹ • (X (t + h) - X t)‖ ^ 2 = ∫ ξ, ‖expSlope ξ t h‖ ^ 2 ∂(spectralMeasure X) := by
    simpa only [expSlope, ofReal_zero, inv_zero, zero_smul, zero_mul, sub_zero] using
      hX.norm_slope_sub_slope_sq_eq_integral hc t h 0
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ sq_nonneg _), hsq]

end DerivSeminormed

section Deriv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {X X' : ℝ → E}

/-- **Mean-square differentiability at a point implies finite second spectral moment.**
Neither completeness of `E` nor an explicit continuity hypothesis is needed. -/
theorem integrable_sq_spectralMeasure_of_hasDerivAt (hX : IsInnerStationary ℂ X) {v : E} {t₀ : ℝ}
    (hd : HasDerivAt X v t₀) : Integrable (fun ξ : ℝ ↦ ξ ^ 2) (spectralMeasure X) := by
  have hc : ContinuousAt X 0 := hX.continuousAt_zero_of_continuousAt hd.continuousAt
  let δ : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hδ : Tendsto δ atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n ↦ by simp [δ],
      Eventually.of_forall fun n ↦ inv_ne_zero (by positivity)⟩
  have hD := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (((hd.tendsto_slope_zero.comp hδ).norm).pow 2)
  have hlim (ξ : ℝ) : Tendsto (fun n ↦ ENNReal.ofReal (‖expSlope ξ t₀ (δ n)‖ ^ 2))
      atTop (𝓝 (ENNReal.ofReal ((2 * π * ξ) ^ 2))) := by
    have hq := ((tendsto_expSlope ξ t₀).comp hδ).norm.pow 2
    rw [show ‖2 * (π : ℂ) * ξ * I * cexp (2 * π * ξ * t₀ * I)‖ ^ 2 = (2 * π * ξ) ^ 2 by
      rw [norm_mul, ← fourierAtom_neg_real, norm_fourierAtom, mul_one]
      simp [mul_pow, abs_of_pos pi_pos]] at hq
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hq
  have hfatou : ∫⁻ ξ, ENNReal.ofReal ((2 * π * ξ) ^ 2) ∂(spectralMeasure X) ≤
      ENNReal.ofReal (‖v‖ ^ 2) :=
    (lintegral_congr fun ξ ↦ (hlim ξ).liminf_eq.symm).trans_le <|
      (lintegral_liminf_le fun n ↦ by unfold expSlope; fun_prop).trans_eq <| by
        simp_rw [hX.lintegral_norm_expSlope_sq hc]; exact hD.liminf_eq
  have hint2pi : Integrable (fun ξ : ℝ ↦ (2 * π * ξ) ^ 2) (spectralMeasure X) :=
    ⟨(by fun_prop : Continuous fun ξ : ℝ ↦ (2 * π * ξ) ^ 2).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ sq_nonneg _)).mpr
        (hfatou.trans_lt ENNReal.ofReal_lt_top)⟩
  refine (hint2pi.const_mul ((2 * π) ^ 2)⁻¹).congr (ae_of_all _ fun ξ ↦ ?_)
  dsimp only; rw [mul_pow (2 * π) ξ 2, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

/-- Differentiability at a single point implies finite second spectral moment. -/
theorem integrable_sq_spectralMeasure_of_differentiableAt (hX : IsInnerStationary ℂ X) {t₀ : ℝ}
    (hd : DifferentiableAt ℝ X t₀) : Integrable (fun ξ : ℝ ↦ ξ ^ 2) (spectralMeasure X) :=
  hX.integrable_sq_spectralMeasure_of_hasDerivAt hd.hasDerivAt

/-- **Finite second spectral moment implies mean-square differentiability** in a complete space. -/
theorem differentiable_of_integrable_sq_spectralMeasure [CompleteSpace E]
    (hX : IsInnerStationary ℂ X) (hc : ContinuousAt X 0)
    (hsq : Integrable (fun ξ : ℝ ↦ ξ ^ 2) (spectralMeasure X)) : Differentiable ℝ X := by
  intro t
  let D : ℝ → E := fun h ↦ h⁻¹ • (X (t + h) - X t)
  have hdist : Tendsto (fun p : ℝ × ℝ ↦ dist (D p.fst) (D p.snd))
      ((𝓝[≠] (0 : ℝ)) ×ˢ (𝓝[≠] (0 : ℝ))) (𝓝 0) := by
    have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp
      (tendsto_integral_norm_expSlope_sub_sq hsq t)
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun p ↦ by
      dsimp only [Function.comp_apply]
      rw [← hX.norm_slope_sub_slope_sq_eq_integral hc t p.fst p.snd,
        Real.sqrt_sq (norm_nonneg _), dist_eq_norm]
  have hcauchy : Cauchy (Filter.map D (𝓝[≠] (0 : ℝ))) :=
    cauchy_map_iff'.2 (tendsto_uniformity_iff_dist_tendsto_zero.2 hdist)
  obtain ⟨v, hv⟩ := CompleteSpace.complete hcauchy
  exact (hasDerivAt_iff_tendsto_slope_zero.mpr hv).differentiableAt

/-- **Mean-square differentiability at a point** is equivalent to finite second spectral moment. -/
theorem differentiableAt_iff_integrable_sq_spectralMeasure [CompleteSpace E]
    (hX : IsInnerStationary ℂ X) (hc : ContinuousAt X 0) (t : ℝ) :
    DifferentiableAt ℝ X t ↔ Integrable (fun ξ : ℝ ↦ ξ ^ 2) (spectralMeasure X) :=
  ⟨hX.integrable_sq_spectralMeasure_of_differentiableAt,
    fun hsq ↦ hX.differentiable_of_integrable_sq_spectralMeasure hc hsq t⟩

/-- **Mean-square differentiability** is equivalent to finite second spectral moment. -/
theorem differentiable_iff_integrable_sq_spectralMeasure [CompleteSpace E]
    (hX : IsInnerStationary ℂ X) (hc : ContinuousAt X 0) :
    Differentiable ℝ X ↔ Integrable (fun ξ : ℝ ↦ ξ ^ 2) (spectralMeasure X) :=
  ⟨fun hd ↦ hX.integrable_sq_spectralMeasure_of_differentiableAt (hd 0),
    hX.differentiable_of_integrable_sq_spectralMeasure hc⟩

/-- **Mean-square differentiability (existential form).** -/
theorem exists_hasDerivAt_iff [CompleteSpace E] (hX : IsInnerStationary ℂ X)
    (hc : ContinuousAt X 0) :
    (∃ X' : ℝ → E, ∀ t, HasDerivAt X (X' t) t) ↔
      Integrable (fun ξ : ℝ ↦ ξ ^ 2) (spectralMeasure X) :=
  ⟨fun ⟨_, hd⟩ ↦ hX.integrable_sq_spectralMeasure_of_hasDerivAt (hd 0),
    fun hsq ↦ ⟨deriv X, fun t ↦
      (hX.differentiable_of_integrable_sq_spectralMeasure hc hsq t).hasDerivAt⟩⟩

private theorem integrable_two_pi_mul_sq (hX : IsInnerStationary ℂ X) {v : E} {t₀ : ℝ}
    (hd : HasDerivAt X v t₀) :
    Integrable (fun ξ : ℝ ↦ (2 * π * ξ) ^ 2) (spectralMeasure X) :=
  ((hX.integrable_sq_spectralMeasure_of_hasDerivAt hd).const_mul ((2 * π) ^ 2)).congr
    (ae_of_all _ fun ξ ↦ by dsimp only; rw [← mul_pow (2 * π) ξ 2])

/-- **Cross-covariance of `X` with a derivative at `t`.** Completeness of `E` is not required. -/
theorem inner_of_hasDerivAt_right (hX : IsInnerStationary ℂ X) {v : E} {t : ℝ}
    (hd : HasDerivAt X v t) (s : ℝ) :
    ⟪X s, v⟫_ℂ =
      ∫ ξ, 2 * π * ξ * I * cexp (2 * π * ξ * (t - s) * I) ∂(spectralMeasure X) := by
  have hc : ContinuousAt X 0 := hX.continuousAt_zero_of_continuousAt hd.continuousAt
  have habs : Integrable (fun ξ : ℝ ↦ |ξ|) (spectralMeasure X) :=
    ((integrable_const (1 : ℝ)).add (hX.integrable_sq_spectralMeasure_of_hasDerivAt hd)).mono'
      continuous_abs.aestronglyMeasurable (ae_of_all _ fun ξ ↦ by
        dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs, abs_abs]
        nlinarith [sq_nonneg (|ξ| - 1), sq_abs ξ])
  have h1 : Tendsto (fun h : ℝ ↦ ⟪X s, h⁻¹ • (X (t + h) - X t)⟫_ℂ) (𝓝[≠] 0) (𝓝 ⟪X s, v⟫_ℂ) :=
    tendsto_const_nhds.inner hd.tendsto_slope_zero
  simp_rw [hX.inner_left_slope_eq_integral hc s t] at h1
  exact tendsto_nhds_unique h1 <| tendsto_integral_filter_of_dominated_convergence
    (fun ξ ↦ 2 * π * |ξ|)
    (Eventually.of_forall fun h ↦ (by unfold expSlope; fun_prop : Continuous fun ξ : ℝ ↦
      conj (cexp (2 * π * ξ * s * I)) * expSlope ξ t h).aestronglyMeasurable)
    (Eventually.of_forall fun h ↦ ae_of_all _ fun ξ ↦ by
      rw [norm_mul, Complex.norm_conj, ← fourierAtom_neg_real, norm_fourierAtom, one_mul]
      exact norm_expSlope_le ξ t h)
    (habs.const_mul (2 * π)) (ae_of_all _ fun ξ ↦ by
      have hlim := (tendsto_expSlope ξ t).const_mul (conj (cexp (2 * π * ξ * s * I)))
      rwa [show conj (cexp (2 * π * ξ * s * I)) * (2 * π * ξ * I * cexp (2 * π * ξ * t * I)) =
        2 * π * ξ * I * cexp (2 * π * ξ * (t - s) * I) by
        rw [← mul_assoc, mul_comm (conj _), mul_assoc, conj_exp_mul_exp, ofReal_sub]] at hlim)

/-- **Covariance of two derivatives.** Completeness of `E` is not required. -/
theorem inner_of_hasDerivAt (hX : IsInnerStationary ℂ X) {v w : E} {s t : ℝ}
    (hds : HasDerivAt X v s) (hdt : HasDerivAt X w t) :
    ⟪v, w⟫_ℂ =
      ∫ ξ, (((2 * π * ξ) ^ 2 : ℝ) : ℂ) * cexp (2 * π * ξ * (t - s) * I) ∂(spectralMeasure X) := by
  have hc : ContinuousAt X 0 := hX.continuousAt_zero_of_continuousAt hds.continuousAt
  have h1 : Tendsto (fun h : ℝ ↦ ⟪h⁻¹ • (X (s + h) - X s), h⁻¹ • (X (t + h) - X t)⟫_ℂ)
      (𝓝[≠] 0) (𝓝 ⟪v, w⟫_ℂ) :=
    hds.tendsto_slope_zero.inner hdt.tendsto_slope_zero
  simp_rw [hX.inner_slope_slope_eq_integral hc s t] at h1
  exact tendsto_nhds_unique h1 <| tendsto_integral_filter_of_dominated_convergence
    (fun ξ ↦ (2 * π * ξ) ^ 2)
    (Eventually.of_forall fun h ↦ (by unfold expSlope; fun_prop : Continuous fun ξ : ℝ ↦
      conj (expSlope ξ s h) * expSlope ξ t h).aestronglyMeasurable)
    (Eventually.of_forall fun h ↦ ae_of_all _ fun ξ ↦ by
      rw [norm_mul, Complex.norm_conj]
      exact (mul_le_mul (norm_expSlope_le ξ s h) (norm_expSlope_le ξ t h) (norm_nonneg _)
        (by positivity)).trans_eq (by rw [← sq, mul_pow, mul_pow, sq_abs]; ring))
    (hX.integrable_two_pi_mul_sq hds) (ae_of_all _ fun ξ ↦ by
      have hlim := (Complex.continuous_conj.continuousAt.tendsto.comp
        (tendsto_expSlope ξ s)).mul (tendsto_expSlope ξ t)
      have hI : conj (2 * (π : ℂ) * ξ * I) * (2 * π * ξ * I) = (((2 * π * ξ) ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        simp [mul_pow, abs_of_pos pi_pos]
      rwa [show conj (2 * (π : ℂ) * ξ * I * cexp (2 * π * ξ * s * I)) *
          (2 * π * ξ * I * cexp (2 * π * ξ * t * I)) =
          (((2 * π * ξ) ^ 2 : ℝ) : ℂ) * cexp (2 * π * ξ * (t - s) * I) by
        rw [map_mul, mul_mul_mul_comm, hI, conj_exp_mul_exp, ofReal_sub]] at hlim)

/-- The squared norm of the derivative of a stationary family is `∫ (2πξ)² dμ(ξ)`. -/
theorem norm_sq_of_hasDerivAt (hX : IsInnerStationary ℂ X) {v : E} {t : ℝ}
    (hd : HasDerivAt X v t) : ‖v‖ ^ 2 = ∫ ξ, (2 * π * ξ) ^ 2 ∂(spectralMeasure X) := by
  have h := hX.inner_of_hasDerivAt hd hd
  simp only [sub_self, mul_zero, zero_mul, Complex.exp_zero, mul_one,
    inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_eq_complex_ofReal] at h
  rw [integral_ofReal, ← RCLike.ofReal_pow] at h; exact RCLike.ofReal_injective h

/-- The derivative process of a differentiable stationary family is stationary. -/
theorem isInnerStationary_of_hasDerivAt (hX : IsInnerStationary ℂ X)
    (hd : ∀ t, HasDerivAt X (X' t) t) : IsInnerStationary ℂ X' :=
  isInnerStationary_iff.mpr fun s t ↦ by
    rw [hX.inner_of_hasDerivAt (hd s) (hd t), hX.inner_of_hasDerivAt (hd 0) (hd (t - s))]
    simp only [ofReal_zero, sub_zero, ofReal_sub]

/-- The autocovariance of the derivative process at lag `τ`, given derivatives at `0` and `τ`. -/
theorem autocov_of_hasDerivAt (hX : IsInnerStationary ℂ X) {τ : ℝ}
    (hd0 : HasDerivAt X (X' 0) 0) (hdτ : HasDerivAt X (X' τ) τ) :
    autocov X' τ =
      ∫ ξ, (((2 * π * ξ) ^ 2 : ℝ) : ℂ) * cexp (2 * π * ξ * τ * I) ∂(spectralMeasure X) := by
  rw [autocov_def, hX.inner_of_hasDerivAt hd0 hdτ]; simp only [ofReal_zero, sub_zero]

/-- The derivative process of a differentiable stationary family is continuous. -/
theorem continuous_of_hasDerivAt (hX : IsInnerStationary ℂ X)
    (hd : ∀ t, HasDerivAt X (X' t) t) : Continuous X' :=
  (hX.isInnerStationary_of_hasDerivAt hd).continuous_of_autocov_eq_integral
    fun τ ↦ hX.autocov_of_hasDerivAt (hd 0) (hd τ)

/-- **Spectral measure of the derivative process.** Differentiating a stationary family multiplies
its spectral measure by `(2πξ)²`. Completeness of `E` is not required. -/
theorem spectralMeasure_of_hasDerivAt (hX : IsInnerStationary ℂ X)
    (hd : ∀ t, HasDerivAt X (X' t) t) :
    spectralMeasure X' =
      (spectralMeasure X).withDensity fun ξ ↦ ENNReal.ofReal ((2 * π * ξ) ^ 2) :=
  spectralMeasure_eq_withDensity_of_autocov (hX.integrable_two_pi_mul_sq (hd 0))
    (fun _ ↦ sq_nonneg _) fun τ ↦ hX.autocov_of_hasDerivAt (hd 0) (hd τ)

/-- **The derivative process theorem.** Without completeness of `E`, the derivative `X'` is
stationary and continuous with spectral measure `(2πξ)² dμ(ξ)` and cross-covariance
`⟪X s, X' t⟫ = ∫ 2πiξ exp (2πiξ(t - s)) dμ(ξ)`. -/
theorem spectralMeasure_deriv (hX : IsInnerStationary ℂ X) (hd : ∀ t, HasDerivAt X (X' t) t) :
    IsInnerStationary ℂ X' ∧ Continuous X' ∧
      spectralMeasure X' =
        (spectralMeasure X).withDensity (fun ξ ↦ ENNReal.ofReal ((2 * π * ξ) ^ 2)) ∧
      ∀ s t : ℝ, ⟪X s, X' t⟫_ℂ =
        ∫ ξ, 2 * π * ξ * I * cexp (2 * π * ξ * (t - s) * I) ∂(spectralMeasure X) :=
  ⟨hX.isInnerStationary_of_hasDerivAt hd, hX.continuous_of_hasDerivAt hd,
    hX.spectralMeasure_of_hasDerivAt hd, fun s t ↦ hX.inner_of_hasDerivAt_right (hd t) s⟩

end Deriv

end IsInnerStationary

/-! ### Concrete checks and sharpness examples -/

section Checks

/-- Moving average filter `h = 1_{[0, 1]}`: squared transfer gain is `4 / π²` at `ξ = 1 / 2` and
`4 / (9 π²)` at `ξ = 3 / 2`. -/
example :
    ‖𝓕 (Set.indicator (Set.Icc (0 : ℝ) 1) (1 : ℝ → ℂ)) (1 / 2)‖ ^ 2 = 4 / π ^ 2 ∧
      ‖𝓕 (Set.indicator (Set.Icc (0 : ℝ) 1) (1 : ℝ → ℂ)) (3 / 2)‖ ^ 2 = 4 / (9 * π ^ 2) := by
  have hnorm (ξ : ℝ) : ‖𝓕 (Set.indicator (Set.Icc (0 : ℝ) 1) (1 : ℝ → ℂ)) ξ‖ ^ 2 =
      Real.sinc (π * ξ) ^ 2 := by
    rw [norm_fourier_indicator_Icc_one zero_le_one ξ]
    simp [sq_abs]
  rw [hnorm, hnorm, Real.sinc_of_ne_zero (by positivity), Real.sinc_of_ne_zero (by positivity),
    show Real.sin (π * (1 / 2)) = 1 by rw [mul_one_div, Real.sin_pi_div_two],
    show Real.sin (π * (3 / 2)) = -1 by
      rw [show π * (3 / 2) = π / 2 + π by ring, Real.sin_add_pi, Real.sin_pi_div_two]]
  constructor <;> (simp only [div_eq_mul_inv, mul_inv, inv_inv, mul_pow, inv_pow]; ring)

/-- Pure tone `X t = exp (2πiνt) • z`: filtering by `h` scales `z` by `𝓕 h ν`, and
differentiation multiplies the spectral mass at `ν` by `(2πν)²`. -/
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (ν : ℝ) (z : E) (h : ℝ → ℂ) :
    (∀ t : ℝ, ∫ s, h s • (cexp (2 * π * ν * (t - s) * I) • z) =
        (𝓕 h ν * cexp (2 * π * ν * t * I)) • z) ∧
      spectralMeasure (fun t : ℝ ↦ (2 * π * ν * I * cexp (2 * π * ν * t * I)) • z) =
        ENNReal.ofReal ((2 * π * ν) ^ 2 * ‖z‖ ^ 2) • Measure.dirac ν := by
  refine ⟨fun t ↦ ?_, ?_⟩
  · simp_rw [show ∀ s : ℝ, h s • (cexp (2 * π * ν * (t - s) * I) • z) =
        (cexp (((-2 * π * s * ν : ℝ) : ℂ) * I) * h s * cexp (2 * π * ν * t * I)) • z from
        fun s ↦ by
          rw [smul_smul]; congr 1
          rw [show cexp (2 * π * ν * (t - s) * I) =
            cexp (((-2 * π * s * ν : ℝ) : ℂ) * I) * cexp (2 * π * ν * t * I) by
            rw [← Complex.exp_add]; congr 1; push_cast; ring]; ring,
      integral_smul_const, integral_mul_const, Real.fourier_real_eq_integral_exp_smul, smul_eq_mul]
  · rw [(isInnerStationary_exp_smul ν z).spectralMeasure_of_hasDerivAt
      (fun t ↦ (IsInnerStationary.hasDerivAt_cexp_two_pi ν t).smul_const z),
      spectralMeasure_exp_smul, withDensity_smul_measure, dirac_withDensity, smul_smul,
      ENNReal.ofReal_mul (sq_nonneg _), mul_comm]

/-- Zero family check: `0 : ℝ → ℂ` is differentiable with finite second spectral moment. -/
example :
    (∃ X' : ℝ → ℂ, ∀ t, HasDerivAt (0 : ℝ → ℂ) (X' t) t) ∧
      Integrable (fun ξ : ℝ ↦ ξ ^ 2) (spectralMeasure (0 : ℝ → ℂ)) := by
  have hX : IsInnerStationary ℂ (0 : ℝ → ℂ) := isInnerStationary_iff.mpr fun _ _ ↦ by simp
  exact ⟨⟨0, fun t ↦ hasDerivAt_const t (0 : ℂ)⟩,
    (hX.exists_hasDerivAt_iff continuousAt_const).mp ⟨0, fun t ↦ hasDerivAt_const t (0 : ℂ)⟩⟩

/-- Sharpness of `ContinuousAt X 0` in `exists_hasDerivAt_iff`: `X t = δ_t` in `ℓ²(ℝ)` is
stationary with `spectralMeasure X = 0`, yet not differentiable. -/
example :
    ∃ X : ℝ → lp (fun _ : ℝ ↦ ℂ) 2,
      IsInnerStationary ℂ X ∧ Integrable (fun ξ : ℝ ↦ ξ ^ 2) (spectralMeasure X) ∧
      ¬ ∃ X' : ℝ → lp (fun _ : ℝ ↦ ℂ) 2, ∀ t, HasDerivAt X (X' t) t := by
  let X : ℝ → lp (fun _ : ℝ ↦ ℂ) 2 := fun t ↦ lp.single (E := fun _ : ℝ ↦ ℂ) 2 t (1 : ℂ)
  have hinner (s t : ℝ) : ⟪X s, X t⟫_ℂ = if s = t then 1 else 0 := by
    rw [show X s = lp.single (E := fun _ : ℝ ↦ ℂ) 2 s (1 : ℂ) from rfl,
      show X t = lp.single (E := fun _ : ℝ ↦ ℂ) 2 t (1 : ℂ) from rfl, lp.inner_single_right]
    by_cases hst : s = t <;> simp [lp.single_apply, hst, eq_comm]
  have hX : IsInnerStationary ℂ X := isInnerStationary_iff.mpr fun s t ↦ by
    rw [hinner, hinner]; congr 1; exact propext ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hnc : ¬ ContinuousAt X 0 := fun hc ↦ by
    have hlim : Tendsto (fun n : ℕ ↦ autocov X ((n : ℝ) + 1)⁻¹) atTop (𝓝 1) := by
      have h0 : autocov X 0 = 1 := by rw [autocov_def, hinner]; simp
      exact h0 ▸ (hX.continuousAt_autocov_zero_iff.mpr hc).tendsto.comp
        (tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n ↦ one_div _)
    simp_rw [show ∀ n : ℕ, autocov X ((n : ℝ) + 1)⁻¹ = 0 from fun n ↦ by
      simp [autocov_def, hinner, (by positivity : (0 : ℝ) < ((n : ℝ) + 1)⁻¹).ne]] at hlim
    exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds hlim)
  exact ⟨X, hX, by
      rw [hX.spectralMeasure_eq_zero_of_not_continuousAt hnc]
      exact integrable_zero_measure,
    fun ⟨_, hd⟩ ↦ hnc (hd 0).continuousAt⟩

/-- Sharpness of `[CompleteSpace E]` in `filter_spectralMeasure`: in the incomplete finitely
supported subspace `lp.finiteSupport ℂ ℕ ℂ 2` of `ℓ²(ℕ)`, the constant unit process `X t = e₀` has
zero Bochner filter output against `1_{[0, 1]}` even though its weighted spectral measure is
`δ₀ ≠ 0`. -/
example :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E) (X : ℝ → E),
      IsInnerStationary ℂ X ∧ ContinuousAt X 0 ∧
      (let h : ℝ → ℂ := Set.indicator (Set.Icc (0 : ℝ) 1) (1 : ℝ → ℂ)
       (∀ t, ∫ s, h s • X (t - s) = 0) ∧
         (spectralMeasure X).withDensity (fun ξ ↦ ENNReal.ofReal (‖𝓕 h ξ‖ ^ 2)) ≠ 0) := by
  let E := lp.finiteSupport ℂ ℕ ℂ 2
  let e₀ : E := ⟨lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ), lp.single_mem_finiteSupport 0 1⟩
  let X : ℝ → E := fun _ ↦ e₀
  refine ⟨E, inferInstance, inferInstance, X, isInnerStationary_iff.mpr fun _ _ ↦ rfl,
    continuousAt_const,
    fun _ ↦ integral_of_not_completeSpace (not_completeSpace_finiteSupport_two ℂ),
    fun hzero ↦ ?_⟩
  have hmass : ((spectralMeasure X).withDensity fun ξ ↦
      ENNReal.ofReal (‖𝓕 (Set.indicator (Set.Icc (0 : ℝ) 1) (1 : ℝ → ℂ)) ξ‖ ^ 2))
      Set.univ = ENNReal.ofReal (‖e₀‖ ^ 2) := by
    rw [show spectralMeasure X = ENNReal.ofReal (‖e₀‖ ^ 2) • Measure.dirac 0 by
      simpa only [ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_smul] using
        spectralMeasure_exp_smul (0 : ℝ) e₀,
      withDensity_smul_measure, dirac_withDensity, norm_fourier_indicator_Icc_one zero_le_one]
    simp
  rw [hzero, FunLike.coe_zero, Pi.zero_apply, show ‖e₀‖ = 1 by
      change ‖lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ)‖ = 1
      rw [lp.norm_single (by norm_num), norm_one],
    one_pow, ENNReal.ofReal_one] at hmass
  exact zero_ne_one hmass

end Checks

end TauCeti
