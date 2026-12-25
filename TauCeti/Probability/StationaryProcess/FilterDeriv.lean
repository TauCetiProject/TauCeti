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
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Fourier.PeriodicSinc
import TauCeti.Analysis.InnerProductSpace.Gram.Rigidity
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity

/-!
# Linear filters and mean-square derivatives of stationary processes

This file develops linear time-invariant filtering and mean-square differentiation for
continuous-time second-order stationary families `X : ℝ → E` in a complex inner product space,
reusing `TauCeti.IsInnerStationary`, `TauCeti.autocov`, and `TauCeti.spectralMeasure`.

## Main results

* **Linear time-invariant filters**: `TauCeti.IsInnerStationary.isInnerStationary_filter`,
  `TauCeti.IsInnerStationary.integrable_smul_sub`, `TauCeti.IsInnerStationary.continuous_filter`,
  `TauCeti.IsInnerStationary.inner_filter_right`, `TauCeti.IsInnerStationary.inner_filter_filter`,
  `TauCeti.IsInnerStationary.autocov_filter`, and
  `TauCeti.IsInnerStationary.filter_spectralMeasure`.
* **Mean-square differentiability**:
  `TauCeti.IsInnerStationary.integrable_sq_spectralMeasure_of_hasDerivAt`,
  `TauCeti.IsInnerStationary.differentiableAt_iff_integrable_sq_spectralMeasure`,
  `TauCeti.IsInnerStationary.differentiable_iff_integrable_sq_spectralMeasure`, and
  `TauCeti.IsInnerStationary.exists_hasDerivAt_iff`.
* **The derivative process**: `TauCeti.IsInnerStationary.inner_of_hasDerivAt_right`,
  `TauCeti.IsInnerStationary.inner_of_hasDerivAt`,
  `TauCeti.IsInnerStationary.isInnerStationary_of_hasDerivAt`,
  `TauCeti.IsInnerStationary.continuous_of_hasDerivAt`,
  `TauCeti.IsInnerStationary.spectralMeasure_of_hasDerivAt`, and
  `TauCeti.IsInnerStationary.spectralMeasure_deriv`.

## References

* G. Lindgren, *Lectures on Stationary Stochastic Processes*, Lund University, 2006, Section 2.1
  (p. 28), Lemma 2.3 and Theorem 2:12 (pp. 46–47), Section 4.4.2 and Example 4:6 (pp. 101–105).
* B. Hajek, *Random Processes for Engineers*, Cambridge University Press, 2015, Section 8.1
  (eq. (8.10), p. 266) and Section 8.2 (p. 268).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Real Topology
open scoped ComplexConjugate ENNReal FourierTransform InnerProductSpace

namespace TauCeti

namespace IsInnerStationary

private theorem norm_cexp_two_pi (a b : ℝ) : ‖cexp (2 * π * a * b * I)‖ = 1 := by
  convert Complex.norm_exp_ofReal_mul_I (2 * π * a * b) using 2; push_cast; ring

private theorem hasDerivAt_cexp_two_pi (ξ t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ cexp (2 * π * ξ * u * I))
      (2 * π * ξ * I * cexp (2 * π * ξ * t * I)) t := by
  have hlin : HasDerivAt (fun u : ℝ ↦ 2 * (π : ℂ) * ξ * u * I) (2 * π * ξ * I) t := by
    simpa only [Complex.ofRealCLM_apply, ofReal_one, mul_one] using
      ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (2 * (π : ℂ) * ξ)).mul_const I
  simpa only [mul_comm (cexp _)] using hlin.cexp

/-! ### Continuity criteria for stationary families -/

section Continuity

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℂ E] {X : ℝ → E}

/-- A stationary family continuous at some point `t₀` is continuous at `0`. -/
theorem continuousAt_zero_of_continuousAt (hX : IsInnerStationary ℂ X) {t₀ : ℝ}
    (hc : ContinuousAt X t₀) : ContinuousAt X 0 := by
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hshift : Tendsto (fun u ↦ t₀ + u) (𝓝 0) (𝓝 t₀) := by
    simpa only [add_zero] using (continuous_const_add t₀).tendsto 0
  refine ((tendsto_iff_norm_sub_tendsto_zero.mp hc).comp hshift).congr fun u ↦ ?_
  simp only [Function.comp_apply, hX.norm_sub_eq t₀ (t₀ + u), add_sub_cancel_left]

/-- A stationary family continuous at any single point is continuous everywhere. -/
theorem continuous_of_continuousAt (hX : IsInnerStationary ℂ X) {t₀ : ℝ}
    (hc : ContinuousAt X t₀) : Continuous X :=
  hX.continuous_of_continuousAt_zero (hX.continuousAt_zero_of_continuousAt hc)

/-- `‖X τ - X 0‖² = 2 Re (C(0) - C(τ))` for a stationary family. -/
theorem norm_sub_zero_sq (hX : IsInnerStationary ℂ X) (τ : ℝ) :
    ‖X τ - X 0‖ ^ 2 = 2 * (autocov X 0 - autocov X τ).re := by
  rw [@norm_sub_sq ℂ, hX.norm_apply_eq τ, sub_re, autocov_zero, ← ofReal_pow, ofReal_re,
    autocov_def, ← inner_conj_symm (X 0) (X τ), RCLike.re_to_complex, conj_re]; ring

/-- A stationary family is continuous if and only if its autocovariance is continuous at `0`. -/
theorem continuous_iff_continuousAt_autocov_zero (hX : IsInnerStationary ℂ X) :
    Continuous X ↔ ContinuousAt (autocov X) 0 := by
  refine ⟨fun h ↦ h.autocov.continuousAt, fun hc ↦ hX.continuous_of_continuousAt_zero ?_⟩
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun τ ↦ ‖X τ - X 0‖ ^ 2) (𝓝 0) (𝓝 0) := by
    simp_rw [hX.norm_sub_zero_sq]
    simpa only [Function.comp_def, sub_self, zero_re, mul_zero] using
      ((by fun_prop : Continuous fun z : ℂ ↦ 2 * (autocov X 0 - z).re).continuousAt.tendsto).comp hc
  have hsqrt : Tendsto (fun τ ↦ √(‖X τ - X 0‖ ^ 2)) (𝓝 0) (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  exact hsqrt.congr fun τ ↦ Real.sqrt_sq (norm_nonneg _)

private theorem continuous_of_autocov_eq_integral (hX : IsInnerStationary ℂ X) {μ : Measure ℝ}
    {g : ℝ → ℂ} (hg : Integrable g μ)
    (hcov : ∀ τ, autocov X τ = ∫ ξ, g ξ * cexp (2 * π * ξ * τ * I) ∂μ) : Continuous X := by
  rw [hX.continuous_iff_continuousAt_autocov_zero, show autocov X = _ from funext hcov]
  exact tendsto_integral_filter_of_dominated_convergence (fun ξ ↦ ‖g ξ‖)
    (Eventually.of_forall fun τ : ℝ ↦ hg.aestronglyMeasurable.mul
      (by fun_prop : Continuous fun ξ : ℝ ↦ cexp (2 * π * ξ * τ * I)).aestronglyMeasurable)
    (Eventually.of_forall fun τ ↦ ae_of_all _ fun ξ ↦ by rw [norm_mul, norm_cexp_two_pi, mul_one])
    hg.norm (ae_of_all _ fun ξ ↦ (by fun_prop : Continuous fun τ : ℝ ↦
      g ξ * cexp (2 * π * ξ * τ * I)).continuousAt.tendsto)

private theorem spectralMeasure_eq_withDensity_of_autocov {μ : Measure ℝ} {f : ℝ → ℝ}
    (hf : Integrable f μ) (hnn : ∀ ξ, 0 ≤ f ξ)
    (hcov : ∀ τ, autocov X τ = ∫ ξ, (f ξ : ℂ) * cexp (2 * π * ξ * τ * I) ∂μ) :
    spectralMeasure X = μ.withDensity fun ξ ↦ ENNReal.ofReal (f ξ) := by
  have : IsFiniteMeasure (μ.withDensity fun ξ ↦ ENNReal.ofReal (f ξ)) :=
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
          ← ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ hnn)]
        exact ENNReal.ofReal_lt_top⟩
  refine (Measure.eq_spectralMeasure _ fun τ ↦ ?_).symm
  rw [hcov τ, TauCeti.MeasureTheory.integral_withDensity_ofReal
    hf.aestronglyMeasurable.aemeasurable (ae_of_all _ hnn)]
  simp only [Complex.real_smul]

end Continuity

/-! ### Linear time-invariant filters -/

section Filter

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {X Y : ℝ → E}

private theorem fourier_eq_zero_of_not_integrable {h : ℝ → ℂ} (hh : ¬ Integrable h) (ξ : ℝ) :
    𝓕 h ξ = 0 := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  refine integral_undef fun hint ↦ hh <|
    (hint.bdd_mul (f := fun v : ℝ ↦ cexp (((2 * π * v * ξ : ℝ) : ℂ) * I)) (by fun_prop)
      (ae_of_all _ fun v ↦ by rw [norm_exp_ofReal_mul_I])).congr (ae_of_all _ fun v ↦ by
        dsimp only; rw [smul_eq_mul, ← mul_assoc, ← Complex.exp_add,
          show ((2 * π * v * ξ : ℝ) : ℂ) * I + ((-2 * π * v * ξ : ℝ) : ℂ) * I = 0 by
            push_cast; ring, Complex.exp_zero, one_mul])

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

/-- If `X` is stationary and continuous at `0`, and `h : ℝ → ℂ` is integrable, then
`s ↦ h s • X (t - s)` is integrable for every `t`. -/
theorem integrable_smul_sub (hX : IsInnerStationary ℂ X) (hc : ContinuousAt X 0)
    {h : ℝ → ℂ} (hh : Integrable h) (t : ℝ) : Integrable (fun s ↦ h s • X (t - s)) :=
  hh.smul_bdd ‖X 0‖
    ((hX.continuous_of_continuousAt_zero hc).comp (continuous_sub_left t)).aestronglyMeasurable
    (ae_of_all _ fun s ↦ (hX.norm_apply_eq (t - s)).le)

private theorem integral_smul_sub_eq_zero_of_not_integrable (hX : IsInnerStationary ℂ X)
    (hc : ContinuousAt X 0) {h : ℝ → ℂ} (hh : ¬ Integrable h) (t : ℝ) :
    ∫ s, h s • X (t - s) = 0 := by
  by_cases h0 : X 0 = 0
  · simp [fun u ↦ norm_eq_zero.mp ((hX.norm_apply_eq u).trans (by simp [h0]))]
  · exact integral_undef fun hint ↦ hh (hX.integrable_of_integrable_smul_sub hc h0 hint)

private theorem inner_filter_right_of_integrable [CompleteSpace E] (hX : IsInnerStationary ℂ X)
    (hc : ContinuousAt X 0) {h : ℝ → ℂ} (hh : Integrable h) (s t : ℝ) :
    ⟪X s, ∫ u, h u • X (t - u)⟫_ℂ =
      ∫ ξ, 𝓕 h ξ * cexp (2 * π * ξ * (t - s) * I) ∂(spectralMeasure X) := by
  rw [← integral_inner (hX.integrable_smul_sub hc hh t)]
  simp_rw [inner_smul_right, hX.inner_eq_autocov, hX.autocov_eq_integral_spectralMeasure hc,
    ← integral_const_mul]
  rw [integral_integral_swap ((hh.norm.mul_prod (integrable_const (1 : ℝ))).mono'
    (hh.aestronglyMeasurable.comp_fst.mul (by fun_prop : Continuous fun p : ℝ × ℝ ↦
      cexp (2 * π * p.snd * ((t - p.fst - s : ℝ) : ℂ) * I)).aestronglyMeasurable)
    (ae_of_all _ fun p ↦ by
      simp only [Function.uncurry, norm_mul, norm_cexp_two_pi p.snd (t - p.fst - s), mul_one,
        le_refl]))]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  simp_rw [show ∀ u : ℝ, cexp (2 * π * ξ * ((t - u - s : ℝ) : ℂ) * I) =
      cexp (((-2 * π * u * ξ : ℝ) : ℂ) * I) * cexp (2 * π * ξ * (t - s) * I) from fun u ↦ by
        rw [← Complex.exp_add]; congr 1; push_cast; ring,
    ← mul_assoc, integral_mul_const, Real.fourier_real_eq_integral_exp_smul, smul_eq_mul,
    mul_comm (h _)]

/-- **Cross-covariance of a stationary family with a linear filter output.**
No integrability assumption on `h` is required. -/
theorem inner_filter_right [CompleteSpace E] (hX : IsInnerStationary ℂ X)
    (hc : ContinuousAt X 0) (h : ℝ → ℂ) (s t : ℝ) :
    ⟪X s, ∫ u, h u • X (t - u)⟫_ℂ =
      ∫ ξ, 𝓕 h ξ * cexp (2 * π * ξ * (t - s) * I) ∂(spectralMeasure X) := by
  by_cases hh : Integrable h
  · exact hX.inner_filter_right_of_integrable hc hh s t
  · simp [hX.integral_smul_sub_eq_zero_of_not_integrable hc hh,
      fourier_eq_zero_of_not_integrable hh]

private theorem conj_fourier_eq_integral (h : ℝ → ℂ) (ξ : ℝ) :
    conj (𝓕 h ξ) = ∫ u : ℝ, conj (h u) * cexp (2 * π * ξ * u * I) := by
  rw [Real.fourier_real_eq_integral_exp_smul, ← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only; rw [smul_eq_mul, map_mul, ← Complex.exp_conj, map_mul, conj_I, conj_ofReal, mul_comm]
  congr 2; push_cast; ring

private theorem inner_filter_filter_of_integrable [CompleteSpace E] (hX : IsInnerStationary ℂ X)
    (hc : ContinuousAt X 0) {h₁ h₂ : ℝ → ℂ} (hh₁ : Integrable h₁) (hh₂ : Integrable h₂)
    (s t : ℝ) :
    ⟪∫ u, h₁ u • X (s - u), ∫ v, h₂ v • X (t - v)⟫_ℂ =
      ∫ ξ, conj (𝓕 h₁ ξ) * 𝓕 h₂ ξ * cexp (2 * π * ξ * (t - s) * I) ∂(spectralMeasure X) := by
  rw [← integral_inner_left (hX.integrable_smul_sub hc hh₁ s)]
  simp_rw [inner_smul_left, hX.inner_filter_right_of_integrable hc hh₂, ← integral_const_mul]
  have hF₂ : Continuous (𝓕 h₂) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hh₂
  rw [integral_integral_swap ((hh₁.norm.mul_prod (integrable_const (∫ v, ‖h₂ v‖))).mono'
    (hh₁.aestronglyMeasurable.star.comp_fst.mul (by fun_prop : Continuous fun p : ℝ × ℝ ↦
      𝓕 h₂ p.snd * cexp (2 * π * p.snd * (t - (s - p.fst : ℝ)) * I)).aestronglyMeasurable)
    (ae_of_all _ fun p ↦ by
      have hnorm : ‖cexp (2 * π * p.snd * (t - (s - p.fst : ℝ)) * I)‖ = 1 := by
        simpa only [ofReal_sub] using norm_cexp_two_pi p.snd (t - (s - p.fst))
      simp only [Function.uncurry, norm_mul, Complex.norm_conj, hnorm, mul_one]
      exact mul_le_mul_of_nonneg_left
        (Real.norm_fourier_le_integral_norm h₂ p.snd) (norm_nonneg _)))]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  simp_rw [show ∀ u : ℝ, conj (h₁ u) * (𝓕 h₂ ξ * cexp (2 * π * ξ * (t - (s - u : ℝ)) * I)) =
      (conj (h₁ u) * cexp (2 * π * ξ * u * I)) * (𝓕 h₂ ξ * cexp (2 * π * ξ * (t - s) * I)) from
      fun u ↦ by
        rw [show cexp (2 * π * ξ * (t - (s - u : ℝ)) * I) =
          cexp (2 * π * ξ * u * I) * cexp (2 * π * ξ * (t - s) * I) by
          rw [← Complex.exp_add]; congr 1; push_cast; ring]; ring,
    integral_mul_const, ← conj_fourier_eq_integral, mul_assoc]

/-- **Cross-covariance of two linear filter outputs.**
No integrability assumption on `h₁` or `h₂` is needed. -/
theorem inner_filter_filter [CompleteSpace E] (hX : IsInnerStationary ℂ X)
    (hc : ContinuousAt X 0) (h₁ h₂ : ℝ → ℂ) (s t : ℝ) :
    ⟪∫ u, h₁ u • X (s - u), ∫ v, h₂ v • X (t - v)⟫_ℂ =
      ∫ ξ, conj (𝓕 h₁ ξ) * 𝓕 h₂ ξ * cexp (2 * π * ξ * (t - s) * I) ∂(spectralMeasure X) := by
  by_cases hh₁ : Integrable h₁
  · by_cases hh₂ : Integrable h₂
    · exact hX.inner_filter_filter_of_integrable hc hh₁ hh₂ s t
    · simp [hX.integral_smul_sub_eq_zero_of_not_integrable hc hh₂,
        fourier_eq_zero_of_not_integrable hh₂]
  · simp [hX.integral_smul_sub_eq_zero_of_not_integrable hc hh₁,
      fourier_eq_zero_of_not_integrable hh₁]

private def rangeVal (X : ℝ → E) (u : ℝ) : (Submodule.span ℂ (Set.range X)).topologicalClosure :=
  ⟨X u, Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨u, rfl⟩)⟩

private theorem span_range_val_closure_eq_top [CompleteSpace E] (X : ℝ → E) :
    (Submodule.span ℂ (Set.range (rangeVal X))).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff, eq_bot_iff]; intro v hv
  refine (Submodule.mem_bot ℂ).mpr (Subtype.ext (inner_self_eq_zero (𝕜 := ℂ).mp (closure_minimal
    (fun w hw ↦ Submodule.span_induction (by
      rintro _ ⟨u, rfl⟩
      have h0 : ⟪X u, (v : E)⟫_ℂ = 0 :=
        (Submodule.mem_orthogonal _ v).mp hv _ (Submodule.subset_span ⟨u, rfl⟩)
      simp only [Set.mem_ofPred_eq, id_eq]; rw [← inner_conj_symm, h0, map_zero]) (by simp)
      (fun _ _ _ _ ha hb ↦ by
        simp only [Set.mem_ofPred_eq, id_eq] at ha hb ⊢; rw [inner_add_right, ha, hb, add_zero])
      (fun c _ _ ha ↦ by
        simp only [Set.mem_ofPred_eq, id_eq] at ha ⊢; rw [inner_smul_right, ha, mul_zero]) hw)
    (isClosed_eq (continuous_const.inner continuous_id) continuous_const) v.property)))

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

/-- **Filtering preserves stationarity.** No completeness, continuity, or integrability is
required. -/
theorem isInnerStationary_filter (hX : IsInnerStationary ℂ X) (h : ℝ → ℂ) :
    IsInnerStationary ℂ fun t ↦ ∫ s, h s • X (t - s) := by
  by_cases hE : CompleteSpace E
  · let M := (Submodule.span ℂ (Set.range X)).topologicalClosure
    let v₀ : M := ∫ s, h s • rangeVal X (-s)
    have hcomp (s r : ℝ) : (hX.shiftIsometry s).comp (hX.shiftIsometry r) =
        hX.shiftIsometry (s + r) := by
      conv_rhs => rw [shiftIsometry]
      refine eq_linearIsometryOfInnerEq _ _ fun u ↦ ?_
      simp only [LinearIsometry.coe_comp, Function.comp_apply, hX.shiftIsometry_apply]
      rw [show u + r + s = u + (s + r) by ring]
    have hzero : hX.shiftIsometry 0 = LinearIsometry.id := by
      rw [shiftIsometry]; exact (eq_linearIsometryOfInnerEq _ _ fun u ↦ by simp).symm
    have hrep (t : ℝ) : ∫ s, h s • X (t - s) = M.subtypeₗᵢ (hX.shiftIsometry t v₀) := by
      change _ = (M.subtypeₗᵢ.comp (hX.shiftIsometry t)) (∫ s, h s • rangeVal X (-s))
      rw [← (M.subtypeₗᵢ.comp (hX.shiftIsometry t)).integral_comp_comm
        (φ := fun s ↦ h s • rangeVal X (-s)) (μ := volume)]
      exact integral_congr_ae (ae_of_all _ fun s ↦ by
        simp only [map_smul, LinearIsometry.coe_comp, Function.comp_apply, Submodule.coe_subtypeₗᵢ,
          Submodule.subtype_apply]
        rw [hX.shiftIsometry_apply]; simp only [rangeVal, neg_add_eq_sub])
    refine isInnerStationary_iff.mpr fun s t ↦ ?_
    rw [hrep s, hrep t, hrep 0, hrep (t - s), M.subtypeₗᵢ.inner_map_map, M.subtypeₗᵢ.inner_map_map,
      hzero, LinearIsometry.id_apply,
      show hX.shiftIsometry t v₀ = hX.shiftIsometry s (hX.shiftIsometry (t - s) v₀) by
        change hX.shiftIsometry t v₀ = ((hX.shiftIsometry s).comp (hX.shiftIsometry (t - s))) v₀
        rw [hcomp, add_sub_cancel],
      (hX.shiftIsometry s).inner_map_map]
  · exact isInnerStationary_iff.mpr fun _ _ ↦ by simp [integral_of_not_completeSpace hE]

/-- The autocovariance of a filtered stationary family is the Fourier transform of `‖𝓕 h‖² dμ`. -/
theorem autocov_filter [CompleteSpace E] (hX : IsInnerStationary ℂ X) (hc : ContinuousAt X 0)
    (h : ℝ → ℂ) (τ : ℝ) :
    autocov (fun t ↦ ∫ s, h s • X (t - s)) τ =
      ∫ ξ, ((‖𝓕 h ξ‖ ^ 2 : ℝ) : ℂ) * cexp (2 * π * ξ * τ * I) ∂(spectralMeasure X) := by
  rw [autocov_def, hX.inner_filter_filter hc h h 0 τ]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  dsimp only
  rw [ofReal_zero, sub_zero, mul_comm (conj (𝓕 h ξ)), Complex.mul_conj, Complex.normSq_eq_norm_sq]

private theorem integrable_norm_fourier_sq (μ : Measure ℝ) [IsFiniteMeasure μ] (h : ℝ → ℂ) :
    Integrable (fun ξ : ℝ ↦ ‖𝓕 h ξ‖ ^ 2) μ := by
  by_cases hh : Integrable h
  · refine Integrable.of_bound ((VectorFourier.fourierIntegral_continuous
        Real.continuous_fourierChar (innerSL ℝ).continuous₂ hh).norm.pow 2).aestronglyMeasurable
      ((∫ v, ‖h v‖) ^ 2) (ae_of_all _ fun ξ ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (Real.norm_fourier_le_integral_norm h ξ) 2)
  · simp only [fourier_eq_zero_of_not_integrable hh, norm_zero, zero_pow two_ne_zero]
    exact integrable_zero _ _ _

/-- **Filtering preserves continuity.** For `X` stationary and continuous at `0`, and any
`h : ℝ → ℂ`, `t ↦ ∫ s, h s • X (t - s)` is continuous. -/
theorem continuous_filter (hX : IsInnerStationary ℂ X) (hc : ContinuousAt X 0) (h : ℝ → ℂ) :
    Continuous fun t ↦ ∫ s, h s • X (t - s) := by
  by_cases hE : CompleteSpace E
  · exact (hX.isInnerStationary_filter h).continuous_of_autocov_eq_integral
      (integrable_norm_fourier_sq (spectralMeasure X) h).ofReal (hX.autocov_filter hc h)
  · simp only [integral_of_not_completeSpace hE]; exact continuous_const

private theorem spectralMeasure_filter [CompleteSpace E] (hX : IsInnerStationary ℂ X)
    (hc : ContinuousAt X 0) (h : ℝ → ℂ) :
    spectralMeasure (fun t ↦ ∫ s, h s • X (t - s)) =
      (spectralMeasure X).withDensity fun ξ ↦ ENNReal.ofReal (‖𝓕 h ξ‖ ^ 2) :=
  spectralMeasure_eq_withDensity_of_autocov (integrable_norm_fourier_sq (spectralMeasure X) h)
    (fun _ ↦ sq_nonneg _) (hX.autocov_filter hc h)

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
    hX.spectralMeasure_filter hc h, hX.inner_filter_right hc h⟩

end Filter

/-! ### Mean-square differentiability and the derivative process -/

section Deriv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {X X' : ℝ → E}

private def expSlope (ξ t h : ℝ) : ℂ :=
  (h : ℂ)⁻¹ * (cexp (2 * π * ξ * (t + h) * I) - cexp (2 * π * ξ * t * I))

private theorem norm_expSlope_le (ξ t h : ℝ) : ‖expSlope ξ t h‖ ≤ 2 * π * |ξ| := by
  rcases eq_or_ne h 0 with rfl | hh
  · simp only [expSlope, ofReal_zero, inv_zero, zero_mul, norm_zero]; positivity
  rw [show expSlope ξ t h = cexp (2 * π * ξ * t * I) *
      ((h : ℂ)⁻¹ * (cexp (I * ↑(2 * π * ξ * h)) - 1)) by
      rw [expSlope, show cexp (2 * π * ξ * (t + h) * I) =
        cexp (2 * π * ξ * t * I) * cexp (I * ↑(2 * π * ξ * h)) by
        rw [← Complex.exp_add]; congr 1; push_cast; ring]; ring,
    norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, norm_cexp_two_pi, one_mul]
  refine (mul_le_mul_of_nonneg_left norm_exp_I_mul_ofReal_sub_one_le
    (inv_nonneg.mpr (abs_nonneg h))).trans_eq ?_
  simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2), abs_of_pos pi_pos]
  rw [mul_comm (2 * π * |ξ|) |h|, ← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hh), one_mul]

private theorem norm_expSlope_le_two_div (ξ t h : ℝ) : ‖expSlope ξ t h‖ ≤ 2 / |h| := by
  rcases eq_or_ne h 0 with rfl | _
  · simp [expSlope]
  rw [expSlope, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans_eq ?_) (inv_nonneg.mpr (abs_nonneg h))
  rw [← ofReal_add, norm_cexp_two_pi, norm_cexp_two_pi]; norm_num

private theorem tendsto_add_nhdsWithin_zero (t : ℝ) :
    Tendsto (fun h : ℝ ↦ t + h) (𝓝[≠] 0) (𝓝[≠] t) :=
  tendsto_nhdsWithin_iff.mpr ⟨by simpa only [add_zero] using
      ((continuous_const_add t).continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds,
    by filter_upwards [self_mem_nhdsWithin] with h hh heq
       exact hh (add_left_cancel (heq.trans (add_zero t).symm))⟩

private theorem tendsto_expSlope (ξ t : ℝ) :
    Tendsto (expSlope ξ t) (𝓝[≠] 0) (𝓝 (2 * π * ξ * I * cexp (2 * π * ξ * t * I))) :=
  ((hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_cexp_two_pi ξ t)).comp
    (tendsto_add_nhdsWithin_zero t)).congr fun h ↦ by
      simp only [Function.comp_apply, slope_def_module, add_sub_cancel_left, expSlope,
        Complex.real_smul, ofReal_inv, ofReal_add]

private theorem conj_exp_mul_exp (ξ a b : ℝ) :
    conj (cexp (2 * π * ξ * a * I)) * cexp (2 * π * ξ * b * I) =
      cexp (2 * π * ξ * ((b - a : ℝ) : ℂ) * I) := by
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1; simp only [map_mul, map_ofNat, conj_ofReal, conj_I, ofReal_sub]; ring

private theorem integrable_exp_spectral (μ : Measure ℝ) [IsFiniteMeasure μ] (τ : ℝ) :
    Integrable (fun ξ : ℝ ↦ cexp (2 * π * ξ * τ * I)) μ :=
  Integrable.of_bound
    (by fun_prop : Continuous fun ξ : ℝ ↦ cexp (2 * π * ξ * τ * I)).aestronglyMeasurable 1
    (ae_of_all _ fun ξ ↦ (norm_cexp_two_pi ξ τ).le)

private theorem inner_slope_slope_eq_integral (hX : IsInnerStationary ℂ X) (hc : ContinuousAt X 0)
    (s t h₁ h₂ : ℝ) :
    ⟪h₁⁻¹ • (X (s + h₁) - X s), h₂⁻¹ • (X (t + h₂) - X t)⟫_ℂ =
      ∫ ξ, conj (expSlope ξ s h₁) * expSlope ξ t h₂ ∂(spectralMeasure X) := by
  have hi (τ : ℝ) := integrable_exp_spectral (spectralMeasure X) τ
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
  have hi (τ : ℝ) := integrable_exp_spectral (spectralMeasure X) τ
  rw [← Complex.coe_smul h⁻¹, inner_smul_right, inner_sub_right, hX.inner_eq_autocov,
    hX.inner_eq_autocov, hX.autocov_eq_integral_spectralMeasure hc,
    hX.autocov_eq_integral_spectralMeasure hc, ← integral_sub (hi _) (hi _), ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  dsimp only [expSlope]
  rw [ofReal_inv, ← ofReal_add, ← conj_exp_mul_exp ξ s (t + h), ← conj_exp_mul_exp ξ s t]; ring

private theorem integrable_conj_expSlope_mul (μ : Measure ℝ) [IsFiniteMeasure μ] (t a b : ℝ) :
    Integrable (fun ξ ↦ conj (expSlope ξ t a) * expSlope ξ t b) μ :=
  Integrable.of_bound
    (by unfold expSlope; fun_prop : Continuous fun ξ ↦
      conj (expSlope ξ t a) * expSlope ξ t b).aestronglyMeasurable
    ((2 / |a|) * (2 / |b|)) (ae_of_all _ fun ξ ↦ by
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul (norm_expSlope_le_two_div ξ t a) (norm_expSlope_le_two_div ξ t b)
        (norm_nonneg _) (by positivity))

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

private theorem hasDerivAt_iff_tendsto_inv_smul_sub {v : E} {t : ℝ} :
    HasDerivAt X v t ↔ Tendsto (fun h : ℝ ↦ h⁻¹ • (X (t + h) - X t)) (𝓝[≠] 0) (𝓝 v) := by
  rw [hasDerivAt_iff_tendsto_slope]
  refine ⟨fun h ↦ (h.comp (tendsto_add_nhdsWithin_zero t)).congr fun u ↦ by simp [slope_def_module],
    fun h ↦ (h.comp (tendsto_nhdsWithin_iff.mpr ⟨by simpa only [sub_self] using
      ((continuous_sub_right t).continuousAt (x := t)).tendsto.mono_left nhdsWithin_le_nhds,
      by filter_upwards [self_mem_nhdsWithin] with u hu; exact sub_ne_zero.mpr hu⟩)).congr
        fun u ↦ by simp [slope_def_module]⟩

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
    ((((hasDerivAt_iff_tendsto_inv_smul_sub.mp hd).comp hδ).norm).pow 2)
  have hlim (ξ : ℝ) : Tendsto (fun n ↦ ENNReal.ofReal (‖expSlope ξ t₀ (δ n)‖ ^ 2))
      atTop (𝓝 (ENNReal.ofReal ((2 * π * ξ) ^ 2))) := by
    have hq := ((tendsto_expSlope ξ t₀).comp hδ).norm.pow 2
    rw [show ‖2 * (π : ℂ) * ξ * I * cexp (2 * π * ξ * t₀ * I)‖ ^ 2 = (2 * π * ξ) ^ 2 by
      simp [norm_cexp_two_pi, mul_pow, abs_of_pos pi_pos]] at hq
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
  have hcauchy : Cauchy (Filter.map D (𝓝[≠] (0 : ℝ))) := by
    rw [cauchy_map_iff', Filter.tendsto_def]; intro U hU
    obtain ⟨ε, hε, hball⟩ := Metric.mem_uniformity_dist.mp hU
    exact Filter.mem_of_superset (hdist (Metric.ball_mem_nhds 0 hε)) fun p hp ↦
      hball (by simpa only [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, sub_zero,
        abs_of_nonneg dist_nonneg] using hp)
  obtain ⟨v, hv⟩ := CompleteSpace.complete hcauchy
  exact (hasDerivAt_iff_tendsto_inv_smul_sub.mpr hv).differentiableAt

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
    tendsto_const_nhds.inner (hasDerivAt_iff_tendsto_inv_smul_sub.mp hd)
  simp_rw [hX.inner_left_slope_eq_integral hc s t] at h1
  exact tendsto_nhds_unique h1 <| tendsto_integral_filter_of_dominated_convergence
    (fun ξ ↦ 2 * π * |ξ|)
    (Eventually.of_forall fun h ↦ (by unfold expSlope; fun_prop : Continuous fun ξ : ℝ ↦
      conj (cexp (2 * π * ξ * s * I)) * expSlope ξ t h).aestronglyMeasurable)
    (Eventually.of_forall fun h ↦ ae_of_all _ fun ξ ↦ by
      rw [norm_mul, Complex.norm_conj, norm_cexp_two_pi, one_mul]; exact norm_expSlope_le ξ t h)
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
    (hasDerivAt_iff_tendsto_inv_smul_sub.mp hds).inner (hasDerivAt_iff_tendsto_inv_smul_sub.mp hdt)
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
    (hX.integrable_two_pi_mul_sq (hd 0)).ofReal fun τ ↦ hX.autocov_of_hasDerivAt (hd 0) (hd τ)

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

private theorem fourier_indicator_Icc_zero_one (ξ : ℝ) :
    𝓕 (Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ (1 : ℂ))) ξ =
      cexp (-(π * ξ * I)) * Real.sinc (π * ξ) := by
  rw [Real.fourier_real_eq_integral_exp_smul,
    show (fun v : ℝ ↦ cexp (((-2 * π * v * ξ : ℝ) : ℂ) * I) •
      Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ (1 : ℂ)) v) =
      Set.indicator (Set.Icc (0 : ℝ) 1) (fun v : ℝ ↦ cexp (2 * ↑(-π * ξ) * I * v)) by
      funext v; by_cases hv : v ∈ Set.Icc (0 : ℝ) 1
      · simp only [Set.indicator_of_mem hv, smul_eq_mul, mul_one]; congr 1; push_cast; ring
      · simp [Set.indicator_of_notMem hv],
    integral_indicator measurableSet_Icc, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
    ← intervalIntegral.integral_of_le zero_le_one,
    Real.integral_exp_two_mul_mul_I_eq_exp_mul_sinc (-π * ξ), neg_mul, Real.sinc_neg]
  congr 2; push_cast; ring

/-- Moving average filter `h = 1_{[0, 1]}`: squared transfer gain is `4 / π²` at `ξ = 1 / 2` and
`4 / (9 π²)` at `ξ = 3 / 2`. -/
example :
    ‖𝓕 (Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ (1 : ℂ))) (1 / 2)‖ ^ 2 = 4 / π ^ 2 ∧
      ‖𝓕 (Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ (1 : ℂ))) (3 / 2)‖ ^ 2 = 4 / (9 * π ^ 2) := by
  have hnorm (ξ : ℝ) : ‖𝓕 (Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ (1 : ℂ))) ξ‖ ^ 2 =
      Real.sinc (π * ξ) ^ 2 := by
    rw [fourier_indicator_Icc_zero_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      show ‖cexp (-(π * ξ * I))‖ = 1 by
        rw [show -((π : ℂ) * ξ * I) = (-(π * ξ) : ℝ) * I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I],
      one_mul, sq_abs]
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
  have hnc : ¬ Continuous fun τ : ℝ ↦ autocov X (-τ) := fun hcont ↦ by
    have h0 : autocov X (-0) = 1 := by rw [neg_zero, autocov_def, hinner]; simp
    have hlim : Tendsto (fun n : ℕ ↦ autocov X (-(((n : ℝ) + 1)⁻¹))) atTop (𝓝 1) :=
      h0 ▸ hcont.continuousAt.tendsto.comp
        (tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n ↦ one_div _)
    simp_rw [show ∀ n : ℕ, autocov X (-(((n : ℝ) + 1)⁻¹)) = 0 from fun n ↦ by
      have : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
      simp [autocov_def, hinner, show (0 : ℝ) ≠ -(((n : ℝ) + 1)⁻¹) by linarith]] at hlim
    exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds hlim)
  exact ⟨X, hX,
    by rw [spectralMeasure_def, bochnerMeasure_eq_zero_of_not fun h ↦ hnc h.left]
       exact integrable_zero_measure,
    fun ⟨_, hd⟩ ↦ hnc (hX.continuous_autocov_neg (hd 0).continuousAt)⟩

private abbrev finSuppSpan : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2) :=
  Submodule.span ℂ (Set.range fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ))

private theorem not_completeSpace_finSuppSpan : ¬ CompleteSpace finSuppSpan := by
  have hfin (x : lp (fun _ : ℕ ↦ ℂ) 2) (hx : x ∈ finSuppSpan) : ∃ N : ℕ, ∀ n ≥ N, x n = 0 :=
    Submodule.span_induction (by rintro _ ⟨k, rfl⟩; exact ⟨k + 1, fun n hn ↦ by
      simp [lp.single_apply, (Nat.ne_of_lt hn).symm]⟩) ⟨0, fun _ _ ↦ rfl⟩
      (by rintro x y _ _ ⟨Nx, hx⟩ ⟨Ny, hy⟩; exact ⟨max Nx Ny, fun n hn ↦ by
        simp [hx n (le_of_max_le_left hn), hy n (le_of_max_le_right hn)]⟩)
      (by rintro c x _ ⟨Nx, hx⟩; exact ⟨Nx, fun n hn ↦ by simp [hx n hn]⟩) hx
  intro hcomp
  let v : lp (fun _ : ℕ ↦ ℂ) 2 := ⟨fun n ↦ ((2 : ℂ)⁻¹) ^ n, by
    rw [memℓp_gen_iff (by norm_num)]
    refine (summable_geometric_of_lt_one (r := (4 : ℝ)⁻¹) (by norm_num) (by norm_num)).congr
      fun n ↦ ?_
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_pow, norm_inv, Complex.norm_ofNat]
    rw [← pow_mul, mul_comm n 2, pow_mul]; norm_num⟩
  obtain ⟨N, hN⟩ := hfin v <| (completeSpace_coe_iff_isComplete.mp hcomp).isClosed.mem_of_tendsto
    (lp.hasSum_single (p := 2) ENNReal.ofNat_ne_top v) (Eventually.of_forall fun s ↦
      Submodule.sum_mem finSuppSpan fun k _ ↦ by
        rw [show lp.single (E := fun _ : ℕ ↦ ℂ) 2 k (v k) =
            v k • lp.single (E := fun _ : ℕ ↦ ℂ) 2 k (1 : ℂ) by
            ext n; by_cases hkn : k = n <;> simp [lp.single_apply, hkn]]
        exact Submodule.smul_mem finSuppSpan _ (Submodule.subset_span ⟨k, rfl⟩))
  exact pow_ne_zero N (inv_ne_zero two_ne_zero) (hN N le_rfl)

/-- Sharpness of `[CompleteSpace E]` in `filter_spectralMeasure`: in the incomplete finitely
supported subspace of `ℓ²(ℕ)`, the constant unit process `X t = e₀` has zero Bochner filter output
against `1_{[0, 1]}` even though its weighted spectral measure is `δ₀ ≠ 0`. -/
example :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E) (X : ℝ → E),
      IsInnerStationary ℂ X ∧ ContinuousAt X 0 ∧
      (let h : ℝ → ℂ := Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ (1 : ℂ))
       (∀ t, ∫ s, h s • X (t - s) = 0) ∧
         (spectralMeasure X).withDensity (fun ξ ↦ ENNReal.ofReal (‖𝓕 h ξ‖ ^ 2)) ≠ 0) := by
  let e₀ : finSuppSpan :=
    ⟨lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ), Submodule.subset_span ⟨0, rfl⟩⟩
  let X : ℝ → finSuppSpan := fun _ ↦ e₀
  refine ⟨finSuppSpan, inferInstance, inferInstance, X, isInnerStationary_iff.mpr fun _ _ ↦ rfl,
    continuousAt_const, fun _ ↦ integral_of_not_completeSpace not_completeSpace_finSuppSpan,
    fun hzero ↦ ?_⟩
  have hmass : ((spectralMeasure X).withDensity fun ξ ↦
      ENNReal.ofReal (‖𝓕 (Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ (1 : ℂ))) ξ‖ ^ 2))
      Set.univ = ENNReal.ofReal (‖e₀‖ ^ 2) := by
    rw [show spectralMeasure X = ENNReal.ofReal (‖e₀‖ ^ 2) • Measure.dirac 0 by
      simpa only [ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_smul] using
        spectralMeasure_exp_smul (0 : ℝ) e₀,
      withDensity_smul_measure, dirac_withDensity]; simp [fourier_indicator_Icc_zero_one]
  rw [hzero, FunLike.coe_zero, Pi.zero_apply, show ‖e₀‖ = 1 by
      change ‖lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ)‖ = 1
      rw [lp.norm_single (by norm_num), norm_one],
    one_pow, ENNReal.ofReal_one] at hmass
  exact zero_ne_one hmass

end Checks

end TauCeti
