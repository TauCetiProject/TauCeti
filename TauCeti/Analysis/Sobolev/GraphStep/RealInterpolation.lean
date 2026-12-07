/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.KFunctional
public import TauCeti.Analysis.Sobolev.GraphStep.WholeSpace
public import TauCeti.MeasureTheory.Function.Lp.Translation
public import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import TauCeti.Analysis.Convolution.Oscillation
import TauCeti.Analysis.Normed.Interpolation.RealMethod.Contraction
import TauCeti.Analysis.Sobolev.GraphStep.Translation
import TauCeti.MeasureTheory.Integral.Dilation
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The couple of `Lᵖ` and the first-order Sobolev space

For a measure `μ` on a finite-dimensional real normed space `E`, a real Banach space `F` and
`1 ≤ p ≤ ∞`, the first-order Sobolev space `W^{1,p}(μ; F)` is the whole-space weak-derivative graph
`TauCeti.WeakDerivStep μ ⊤ p id` over `Lᵖ(μ; F)`. Taking the field of an element,
`TauCeti.WeakDerivStep.topBaseL`, embeds it in `Lᵖ(μ; F)` without increasing norms. With `Lᵖ(μ; F)`
as the common ambient space this gives the compatible couple
`(Lᵖ(μ; F), W^{1,p}(μ; F))` (`TauCeti.CompatibleCouple.lpWeakDerivStep`). Its real interpolation
spaces `(Lᵖ, W^{1,p})_{s,p}`, `0 < s < 1`, are compared with the fractional Sobolev spaces
`W^{s,p}`.

The sum `Lᵖ + W^{1,p}` is `Lᵖ` with its own norm, and a decomposition of `f ∈ Lᵖ` is determined by
its Sobolev part `u`, so Peetre's `K`-functional is

`K(t, f) = inf_u (‖f - u‖ₚ + t ‖u‖_{W^{1,p}})`

(`TauCeti.CompatibleCouple.kFunctional_lpWeakDerivStep_fstToSum`). On the whole space with an
additive Haar measure, a Sobolev function satisfies the translation estimate
`‖u(· + h) - u‖ₚ ≤ ‖h‖ ‖u‖_{W^{1,p}}`
(`TauCeti.WeakDerivStep.norm_translateLp_topBaseL_sub_le`), and an `Lᵖ` function moves by at most
twice its norm. Applied to the two parts of a decomposition this bounds the translation increments
of `f` by the `K`-functional at the length of the step,

`‖f(· + h) - f‖ₚ ≤ 2 K(‖h‖, f)`

(`TauCeti.CompatibleCouple.norm_translateLp_sub_le_kFunctional_lpWeakDerivStep`), for every
`1 ≤ p ≤ ∞` and every Banach space `F`. Conversely, for `p < ∞` the decomposition of `f` into
`f - ρ_t ⋆ f` and the mollification `ρ_t ⋆ f ∈ W^{1,p}` at scale `t` bounds the `K`-functional by
the averaged translation increments,

`K(t, f) ≤ B (t ‖f‖ₚ + ⨍_{B(0, t)} ‖f(· + h) - f‖ₚ dh)`

(`TauCeti.CompatibleCouple.exists_kFunctional_lpWeakDerivStep_fstToSum_le`). Both terms of the
mollification are controlled by the oscillation of the translates of `f` on `B(0, t)`, the
derivative term because `Dρ_t` has integral zero. Integrated against `‖h‖ ^ -(d + s p)`, the two
bounds identify the real interpolation spaces with the fractional Sobolev spaces,
`TauCeti.FractionalSobolev.kMethodEquiv`.

## References

* J. Bergh and J. Löfström, *Interpolation Spaces. An Introduction*, Grundlehren 223, Springer,
  1976, §3.1 (the `K`-functional).
* L. C. Evans, *Partial Differential Equations*, 2nd ed., §5.3.1 (mollification in Sobolev spaces).
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces, Volume I*,
  Springer, 2016, Chapter 2 (Banach-valued fractional Sobolev spaces) and Appendix C (the real
  method).
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace Module Metric
open scoped ENNReal NNReal Convolution

namespace TauCeti

namespace CompatibleCouple

variable {E F : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {μ : Measure E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

section FiniteOnCompacts

variable [IsFiniteMeasureOnCompacts μ]

variable (F μ p) in
/-- The compatible couple `(Lᵖ(μ; F), W^{1,p}(μ; F))` in the common ambient space `Lᵖ(μ; F)`: the
first space embeds by the identity and the first-order Sobolev space, the whole-space
weak-derivative graph over `Lᵖ(μ; F)`, by its field `TauCeti.WeakDerivStep.topBaseL`. -/
def lpWeakDerivStep : CompatibleCouple ℝ (Lp F p μ)
    (WeakDerivStep μ ⊤ p (ContinuousLinearMap.id ℝ (Lp F p (μ.restrict (⊤ : Opens E)))))
    (Lp F p μ) where
  embed₀ := ContinuousLinearMap.id ℝ _
  embed₁ := WeakDerivStep.topBaseL _
  embed₀_injective := Function.injective_id
  embed₁_injective := WeakDerivStep.topBaseL_injective Function.injective_id

@[simp]
theorem lpWeakDerivStep_embed₀ (f : Lp F p μ) : (lpWeakDerivStep F μ p).embed₀ f = f :=
  (rfl)

theorem lpWeakDerivStep_embed₁
    (u : WeakDerivStep μ ⊤ p (ContinuousLinearMap.id ℝ (Lp F p (μ.restrict (⊤ : Opens E))))) :
    (lpWeakDerivStep F μ p).embed₁ u = WeakDerivStep.topBaseL _ u :=
  (rfl)

private theorem lpWeakDerivStep_embed₀_topBaseL
    (u : WeakDerivStep μ ⊤ p (ContinuousLinearMap.id ℝ (Lp F p (μ.restrict (⊤ : Opens E))))) :
    (lpWeakDerivStep F μ p).embed₀ (WeakDerivStep.topBaseL _ u) =
      (lpWeakDerivStep F μ p).embed₁ u := by
  rw [lpWeakDerivStep_embed₀, lpWeakDerivStep_embed₁]

/-- A Sobolev field and the corresponding element of `W^{1,p}` are the same element of the sum
space `Lᵖ + W^{1,p}`. -/
theorem fstToSum_topBaseL_lpWeakDerivStep
    (u : WeakDerivStep μ ⊤ p (ContinuousLinearMap.id ℝ (Lp F p (μ.restrict (⊤ : Opens E))))) :
    (lpWeakDerivStep F μ p).fstToSum (WeakDerivStep.topBaseL _ u) =
      (lpWeakDerivStep F μ p).sndToSum u :=
  fstToSum_eq_sndToSum (C := lpWeakDerivStep F μ p) (ι := WeakDerivStep.topBaseL _)
    lpWeakDerivStep_embed₀_topBaseL u

/-- Every element of the sum space `Lᵖ + W^{1,p}` comes from its image in the ambient space
`Lᵖ(μ; F)`. -/
theorem fstToSum_sumSpaceEmbed_lpWeakDerivStep (v : (lpWeakDerivStep F μ p).SumSpace) :
    (lpWeakDerivStep F μ p).fstToSum ((lpWeakDerivStep F μ p).sumSpaceEmbed v) = v :=
  (lpWeakDerivStep F μ p).sumSpace_ext (sumSpaceEmbed_fstToSum _ _)

/-- **The sum norm of `Lᵖ + W^{1,p}`.** The sum space is `Lᵖ(μ; F)` with its own norm. -/
theorem norm_lpWeakDerivStep_fstToSum (f : Lp F p μ) :
    ‖(lpWeakDerivStep F μ p).fstToSum f‖ = ‖f‖ :=
  norm_fstToSum_of_norm_le (C := lpWeakDerivStep F μ p) (ι := WeakDerivStep.topBaseL _)
    lpWeakDerivStep_embed₀_topBaseL
    (fun u ↦ (WeakDerivStep.norm_topBaseL _ u).trans_le (WeakDerivStep.norm_prev_le _ u)) f

/-- **The `K`-functional of `(Lᵖ, W^{1,p})`.** For `t ≥ 0`, a decomposition of `f ∈ Lᵖ` is
determined by its Sobolev part, and `K(t, f) = inf_u (‖f - u‖ₚ + t ‖u‖_{W^{1,p}})`. -/
theorem kFunctional_lpWeakDerivStep_fstToSum {t : ℝ} (ht : 0 ≤ t) (f : Lp F p μ) :
    (lpWeakDerivStep F μ p).kFunctional t ((lpWeakDerivStep F μ p).fstToSum f) =
      ⨅ u : WeakDerivStep μ ⊤ p (ContinuousLinearMap.id ℝ (Lp F p (μ.restrict (⊤ : Opens E)))),
        ‖f - WeakDerivStep.topBaseL _ u‖ + t * ‖u‖ :=
  kFunctional_fstToSum_eq_iInf (C := lpWeakDerivStep F μ p) (ι := WeakDerivStep.topBaseL _)
    lpWeakDerivStep_embed₀_topBaseL ht f

end FiniteOnCompacts

/-- **Translation increments are controlled by the `K`-functional.** On the whole space with an
additive Haar measure, for every `1 ≤ p ≤ ∞` and every Banach space `F`, translating `f ∈ Lᵖ(μ; F)`
by `h` moves it by at most twice the `K`-functional of `(Lᵖ, W^{1,p})` at the length of the step:
`‖f(· + h) - f‖ₚ ≤ 2 K(‖h‖, f)`. -/
theorem norm_translateLp_sub_le_kFunctional_lpWeakDerivStep [μ.IsAddHaarMeasure] (h : E)
    (f : Lp F p μ) :
    ‖μ.translateLp p h f - f‖ ≤
      2 * (lpWeakDerivStep F μ p).kFunctional ‖h‖ ((lpWeakDerivStep F μ p).fstToSum f) := by
  rw [← div_le_iff₀' two_pos]
  refine (le_kFunctional_iff (norm_nonneg h)).2 fun g u hgu ↦ ?_
  -- the decomposition reads `f = g + u` in `Lᵖ(μ; F)`
  have hf : f = g + WeakDerivStep.topBaseL _ u := (lpWeakDerivStep F μ p).fstToSum_injective <| by
    rw [map_add, fstToSum_topBaseL_lpWeakDerivStep, hgu]
  have hg : ‖μ.translateLp p h g - g‖ ≤ 2 * ‖g‖ :=
    (norm_sub_le _ _).trans_eq (by rw [LinearIsometryEquiv.norm_map, two_mul])
  have hu := WeakDerivStep.norm_translateLp_topBaseL_sub_le h u
  have hsplit : μ.translateLp p h f - f =
      (μ.translateLp p h g - g) +
        (μ.translateLp p h (WeakDerivStep.topBaseL _ u) - WeakDerivStep.topBaseL _ u) := by
    rw [hf, map_add]
    abel
  have hle : ‖μ.translateLp p h f - f‖ ≤ 2 * ‖g‖ + ‖h‖ * ‖u‖ := by
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add hg hu)
  have hhu : 0 ≤ ‖h‖ * ‖u‖ := by positivity
  rw [div_le_iff₀' two_pos]
  linarith


section Mollification

variable [μ.IsAddHaarMeasure]

omit [CompleteSpace F] in
/-- The translation increments `y ↦ ‖f(· - y) - f‖ₚ` are integrable on every ball, and their
average over `B(0, t)` is that of `h ↦ ‖f(· + h) - f‖ₚ`. -/
private theorem integrableOn_norm_translateLp_neg_sub (hp : p ≠ ∞) (f : Lp F p μ) (t : ℝ) :
    IntegrableOn (fun y : E ↦ ‖μ.translateLp p (-y) f - f‖) (ball 0 t) μ ∧
      ⨍ y in ball (0 : E) t, ‖μ.translateLp p (-y) f - f‖ ∂μ =
        ⨍ h in ball (0 : E) t, ‖μ.translateLp p h f - f‖ ∂μ := by
  refine ⟨?_, by simp only [Measure.norm_translateLp_neg_sub]⟩
  exact (((((Measure.continuous_translateLp hp f).comp continuous_neg).sub
    continuous_const).norm.locallyIntegrable).integrableOn_isCompact
      (isCompact_closedBall 0 t)).mono_set ball_subset_closedBall

omit [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The dilation `ρ_t(y) = t⁻ᵈ ρ(t⁻¹ • y)` of a compactly supported `C¹` kernel is a compactly
supported `C¹` kernel. -/
private theorem hasCompactSupport_contDiff_dilation {ρ : E → ℝ} (hρc : HasCompactSupport ρ)
    (hρ : ContDiff ℝ 1 ρ) {t : ℝ} (ht : 0 < t) :
    HasCompactSupport (fun y ↦ (t ^ finrank ℝ E)⁻¹ • ρ (t⁻¹ • y)) ∧
      ContDiff ℝ 1 fun y ↦ (t ^ finrank ℝ E)⁻¹ • ρ (t⁻¹ • y) :=
  ⟨(hρc.comp_smul (inv_ne_zero ht.ne')).smul_left (f := fun _ ↦ (t ^ finrank ℝ E)⁻¹),
    (hρ.comp (contDiff_const_smul t⁻¹)).const_smul _⟩

/-- **The mollification error.** For a kernel `ρ` of integral one supported in the unit ball with
`|ρ| ≤ K₀`, the dilation `ρ_t(y) = t⁻ᵈ ρ(t⁻¹ • y)` satisfies
`‖ρ_t ⋆ f - f‖ₚ ≤ K₀ μ(B(0, 1)) ⨍_{B(0, t)} ‖f(· + h) - f‖ₚ dh`. -/
private theorem norm_convolutionLp_dilation_sub_le (hp : p ≠ ∞) {ρ : E → ℝ}
    (hρc : HasCompactSupport ρ) (hρ : Continuous ρ) (hρs : tsupport ρ ⊆ ball 0 1)
    (hρ1 : ∫ y, ρ y ∂μ = 1) {K₀ : ℝ} (hK₀ : ∀ y, ‖ρ y‖ ≤ K₀) (f : Lp F p μ) {t : ℝ}
    (ht : 0 < t) :
    ‖convolutionLp hp (fun y ↦ (t ^ finrank ℝ E)⁻¹ • ρ (t⁻¹ • y)) μ f - f‖ ≤
      K₀ * μ.real (ball 0 1) * ⨍ h in ball (0 : E) t, ‖μ.translateLp p h f - f‖ ∂μ := by
  have hρti : Integrable (fun y ↦ (t ^ finrank ℝ E)⁻¹ • ρ (t⁻¹ • y)) μ :=
    (hρ.integrable_of_hasCompactSupport hρc).inv_pow_finrank_smul_comp_inv_smul t
  have hg : IntegrableOn (fun y : E ↦ μ.translateLp p (-y) f) (ball 0 (t * 1)) μ := by
    rw [mul_one]
    exact ((((Measure.continuous_translateLp hp f).comp continuous_neg).locallyIntegrable
      (μ := μ)).integrableOn_isCompact (isCompact_closedBall 0 t)).mono_set ball_subset_closedBall
  have h := norm_integral_comp_inv_smul_smul_sub_le (μ := μ) ρ hρ.aestronglyMeasurable
    ((subset_tsupport ρ).trans hρs) (.of_forall hK₀) ht hg f
  rw [hρ1, one_smul, mul_one, ← convolutionLp_apply hp hρti f,
    (integrableOn_norm_translateLp_neg_sub hp f t).2] at h
  exact h

omit [FiniteDimensional ℝ E] [CompleteSpace F] in
/-- The integrand of `HasCompactSupport.eLpNorm_fderiv_convolution_left_le_lintegral` for
the dilation `ρ_t(y) = t⁻ᵈ ρ(t⁻¹ • y)`: `‖Dρ_t(y)‖ ‖f(· - y) - f‖ₚ` is at most
`t⁻ᵈ⁻¹ K₁ ‖f(· - y) - f‖ₚ` on `B(0, t)` and vanishes outside. -/
private theorem enorm_fderiv_dilation_mul_eLpNorm_le {ρ : E → ℝ} (hρ : ContDiff ℝ 1 ρ)
    (hρs : tsupport ρ ⊆ ball 0 1) {K₁ : ℝ} (hK₁ : ∀ y, ‖fderiv ℝ ρ y‖ ≤ K₁) (f : Lp F p μ)
    {t : ℝ} (ht : 0 < t) (y : E) :
    ‖fderiv ℝ (fun y ↦ (t ^ finrank ℝ E)⁻¹ • ρ (t⁻¹ • y)) y‖ₑ *
        eLpNorm (fun x ↦ f (x - y) - f x) p μ ≤
      (ball 0 t).indicator (fun y ↦ ENNReal.ofReal ((t ^ finrank ℝ E)⁻¹ * t⁻¹ * K₁) *
        ENNReal.ofReal ‖μ.translateLp p (-y) f - f‖) y := by
  have hτ : eLpNorm (fun x ↦ f (x - y) - f x) p μ =
      ENNReal.ofReal ‖μ.translateLp p (-y) f - f‖ := by
    rw [ofReal_norm, Measure.enorm_translateLp_sub]
    simp only [sub_eq_add_neg]
  have h : DifferentiableAt ℝ (fun y ↦ ρ (t⁻¹ • y)) y :=
    (hρ.differentiable one_ne_zero _).comp y (differentiableAt_id.const_smul t⁻¹)
  rw [hτ, fderiv_fun_const_smul h, fderiv_comp_smul]
  by_cases hy : y ∈ ball (0 : E) t
  · rw [Set.indicator_of_mem hy, ← ofReal_norm]
    gcongr
    rw [norm_smul, norm_smul, norm_inv, norm_inv, norm_pow, Real.norm_of_nonneg ht.le, mul_assoc]
    gcongr
    exact hK₁ _
  · have hy' : t⁻¹ • y ∉ tsupport ρ := fun h ↦ by
      have h1 := hρs h
      rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg ht.le,
        inv_mul_lt_iff₀ ht, mul_one] at h1
      exact hy (mem_ball_zero_iff.2 h1)
    rw [Set.indicator_of_notMem hy, fderiv_of_notMem_tsupport ℝ hy', smul_zero, smul_zero,
      ← ofReal_norm, norm_zero, ENNReal.ofReal_zero, zero_mul]

/-- **The derivative of a mollification.** For a `C¹` kernel `ρ` supported in the unit ball with
`‖Dρ‖ ≤ K₁`, the dilation `ρ_t(y) = t⁻ᵈ ρ(t⁻¹ • y)` satisfies
`‖D(ρ_t ⋆ f)‖ₚ ≤ t⁻¹ K₁ μ(B(0, 1)) ⨍_{B(0, t)} ‖f(· + h) - f‖ₚ dh`, because `Dρ_t` has integral
zero and size at most `t⁻ᵈ⁻¹ K₁` on `B(0, t)`. -/
private theorem eLpNorm_fderiv_convolution_dilation_le (hp : p ≠ ∞) {ρ : E → ℝ}
    (hρc : HasCompactSupport ρ) (hρ : ContDiff ℝ 1 ρ) (hρs : tsupport ρ ⊆ ball 0 1) {K₁ : ℝ}
    (hK₁ : ∀ y, ‖fderiv ℝ ρ y‖ ≤ K₁) (f : Lp F p μ) {t : ℝ} (ht : 0 < t) :
    eLpNorm (fderiv ℝ ((fun y ↦ (t ^ finrank ℝ E)⁻¹ • ρ (t⁻¹ • y)) ⋆[
        ContinuousLinearMap.lsmul ℝ ℝ, μ] (f : E → F))) p μ ≤
      ENNReal.ofReal (t⁻¹ * K₁ * μ.real (ball 0 1) *
        ⨍ h in ball (0 : E) t, ‖μ.translateLp p h f - f‖ ∂μ) := by
  set d := finrank ℝ E
  set c := (t ^ d)⁻¹ * t⁻¹ * K₁ with hc_def
  have hK₁0 : 0 ≤ K₁ := (norm_nonneg _).trans (hK₁ 0)
  obtain ⟨hint, hA⟩ := integrableOn_norm_translateLp_neg_sub hp f t
  have hbound := enorm_fderiv_dilation_mul_eLpNorm_le hρ hρs hK₁ f ht
  obtain ⟨hρtc, hρtd⟩ := hasCompactSupport_contDiff_dilation hρc hρ ht
  have hμ1 : 0 < μ.real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos μ 0 one_pos).ne' measure_ball_lt_top.ne
  calc _ ≤ ∫⁻ y, ‖fderiv ℝ (fun y ↦ (t ^ d)⁻¹ • ρ (t⁻¹ • y)) y‖ₑ *
          eLpNorm (fun x ↦ f (x - y) - f x) p μ ∂μ :=
        hρtc.eLpNorm_fderiv_convolution_left_le_lintegral hρtd
          ((Lp.memLp f).locallyIntegrable Fact.out) Fact.out hp
    _ ≤ ∫⁻ y, (ball 0 t).indicator
          (fun y ↦ ENNReal.ofReal c * ENNReal.ofReal ‖μ.translateLp p (-y) f - f‖) y ∂μ :=
        lintegral_mono hbound
    _ = ENNReal.ofReal (c * ∫ y in ball 0 t, ‖μ.translateLp p (-y) f - f‖ ∂μ) := by
        have hcont : Continuous fun y : E ↦ ‖μ.translateLp p (-y) f - f‖ :=
          (((Measure.continuous_translateLp hp f).comp continuous_neg).sub continuous_const).norm
        rw [lintegral_indicator measurableSet_ball,
          lintegral_const_mul _ hcont.measurable.ennreal_ofReal,
          ← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ norm_nonneg _),
          ← ENNReal.ofReal_mul (by positivity)]
    _ = _ := by
        rw [← hA, setAverage_eq, smul_eq_mul, μ.addHaar_real_ball_of_pos 0 ht, hc_def]
        congr 1
        field_simp
        ring

/-- **Mollification bounds the `K`-functional**, for a fixed kernel. Let `ρ` be a `C¹` kernel of
integral one supported in the open unit ball, with `|ρ| ≤ K₀` and `‖Dρ‖ ≤ K₁`. Splitting `f` into
`f - ρ_t ⋆ f` and the Sobolev function `ρ_t ⋆ f`, where `ρ_t(y) = t⁻ᵈ ρ(t⁻¹ • y)`, gives
`K(t, f) ≤ ‖ρ‖₁ t ‖f‖ₚ + (K₀ + K₁) μ(B(0, 1)) ⨍_{B(0, t)} ‖f(· + h) - f‖ₚ dh`. -/
private theorem kFunctional_lpWeakDerivStep_fstToSum_le_of_kernel (hp : p ≠ ∞) {ρ : E → ℝ}
    (hρc : HasCompactSupport ρ) (hρ : ContDiff ℝ 1 ρ) (hρs : tsupport ρ ⊆ ball 0 1)
    (hρ1 : ∫ y, ρ y ∂μ = 1) {K₀ K₁ : ℝ} (hK₀ : ∀ y, ‖ρ y‖ ≤ K₀)
    (hK₁ : ∀ y, ‖fderiv ℝ ρ y‖ ≤ K₁) (f : Lp F p μ) {t : ℝ} (ht : 0 < t) :
    (lpWeakDerivStep F μ p).kFunctional t ((lpWeakDerivStep F μ p).fstToSum f) ≤
      (∫ y, ‖ρ y‖ ∂μ) * t * ‖f‖ +
        (K₀ + K₁) * μ.real (ball 0 1) * ⨍ h in ball 0 t, ‖μ.translateLp p h f - f‖ ∂μ := by
  set A := ⨍ h in ball (0 : E) t, ‖μ.translateLp p h f - f‖ ∂μ
  have hK₁0 : 0 ≤ K₁ := (norm_nonneg _).trans (hK₁ 0)
  have hA : 0 ≤ A := average_nonneg fun _ ↦ norm_nonneg _
  obtain ⟨hρtc, hρtd⟩ := hasCompactSupport_contDiff_dilation hρc hρ ht
  obtain ⟨w, hw, hDw⟩ := WeakDerivStep.exists_topBaseL_eq_convolutionLp hp hρtc hρtd f
  -- `K(t, f) ≤ ‖f - ρ_t ⋆ f‖ + t ‖ρ_t ⋆ f‖_{W^{1,p}}`
  have hK : (lpWeakDerivStep F μ p).kFunctional t ((lpWeakDerivStep F μ p).fstToSum f) ≤
      ‖f - WeakDerivStep.topBaseL _ w‖ + t * ‖w‖ := by
    rw [kFunctional_lpWeakDerivStep_fstToSum ht.le]
    exact ciInf_le ⟨0, by rintro _ ⟨u, rfl⟩; positivity⟩ w
  have hw_norm : ‖w‖ ≤ ‖WeakDerivStep.topBaseL _ w‖ + ‖WeakDerivStep.topWeakFDerivL _ w‖ := by
    rw [WeakDerivStep.norm_topBaseL, WeakDerivStep.norm_topWeakFDerivL,
      ContinuousLinearMap.id_apply]
    exact WeakDerivStep.norm_le_norm_prev_add_norm_weakFDeriv _ w
  -- Young's inequality for the mollification
  have hval : ‖WeakDerivStep.topBaseL _ w‖ ≤ (∫ y, ‖ρ y‖ ∂μ) * ‖f‖ := by
    rw [hw]
    exact ((convolutionLp hp _ μ).le_opNorm f).trans
      (mul_le_mul_of_nonneg_right (norm_convolutionLp_comp_inv_smul_le hp ρ t) (norm_nonneg f))
  have hsub : ‖f - WeakDerivStep.topBaseL _ w‖ ≤ K₀ * μ.real (ball 0 1) * A := by
    rw [norm_sub_rev, hw]
    exact norm_convolutionLp_dilation_sub_le hp hρc hρ.continuous hρs hρ1 hK₀ f ht
  have hderiv : ‖WeakDerivStep.topWeakFDerivL _ w‖ ≤ t⁻¹ * K₁ * μ.real (ball 0 1) * A := by
    rw [Lp.norm_def, eLpNorm_congr_ae hDw]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity)
      (eLpNorm_fderiv_convolution_dilation_le hp hρc hρ hρs hK₁ f ht)
  calc (lpWeakDerivStep F μ p).kFunctional t ((lpWeakDerivStep F μ p).fstToSum f)
      ≤ K₀ * μ.real (ball 0 1) * A +
          t * ((∫ y, ‖ρ y‖ ∂μ) * ‖f‖ + t⁻¹ * K₁ * μ.real (ball 0 1) * A) := by
        refine hK.trans (add_le_add hsub (mul_le_mul_of_nonneg_left ?_ ht.le))
        exact hw_norm.trans (add_le_add hval hderiv)
    _ = _ := by
        field_simp
        ring

/-- **Mollification bounds the `K`-functional of `(Lᵖ, W^{1,p})`.** For an additive Haar measure
on a finite-dimensional space and `1 ≤ p < ∞`, there is a constant `B`, depending only on the
measure, such that for every Banach space `F`, every `f ∈ Lᵖ(μ; F)` and every `t > 0`,

`K(t, f) ≤ B (t ‖f‖ₚ + ⨍_{B(0, t)} ‖f(· + h) - f‖ₚ dh)`.

The Sobolev part of the decomposition is a mollification of `f` at scale `t`. Together with the
reverse bound `‖f(· + h) - f‖ₚ ≤ 2 K(‖h‖, f)`
(`TauCeti.CompatibleCouple.norm_translateLp_sub_le_kFunctional_lpWeakDerivStep`), this shows that
the `K`-functional at small times is equivalent to the averaged modulus of continuity in `Lᵖ`. -/
theorem exists_kFunctional_lpWeakDerivStep_fstToSum_le (hp : p ≠ ∞) :
    ∃ B : ℝ≥0, ∀ (f : Lp F p μ) {t : ℝ}, 0 < t →
      (lpWeakDerivStep F μ p).kFunctional t ((lpWeakDerivStep F μ p).fstToSum f) ≤
        B * (t * ‖f‖ + ⨍ h in ball (0 : E) t, ‖μ.translateLp p h f - f‖ ∂μ) := by
  let φ : ContDiffBump (0 : E) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have hρc := φ.hasCompactSupport_normed (μ := μ)
  have hρ : ContDiff ℝ 1 (φ.normed μ) := φ.contDiff_normed
  have hρs : tsupport (φ.normed μ) ⊆ ball 0 1 := by
    rw [φ.tsupport_normed_eq]
    exact closedBall_subset_ball (by norm_num [φ])
  obtain ⟨K₀, hK₀⟩ := hρ.continuous.bounded_above_of_compact_support hρc
  obtain ⟨K₁, hK₁⟩ := (hρ.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (hρc.fderiv ℝ)
  have hnorm : ∫ y, ‖φ.normed μ y‖ ∂μ = 1 := by
    simp_rw [Real.norm_of_nonneg (φ.nonneg_normed _)]
    exact φ.integral_normed
  set B : ℝ := max 1 ((K₀ + K₁) * μ.real (ball 0 1))
  refine ⟨B.toNNReal, fun f t ht ↦ ?_⟩
  have h := kFunctional_lpWeakDerivStep_fstToSum_le_of_kernel hp hρc hρ hρs φ.integral_normed
    hK₀ hK₁ f ht
  rw [hnorm, one_mul] at h
  have hA : 0 ≤ ⨍ h in ball (0 : E) t, ‖μ.translateLp p h f - f‖ ∂μ :=
    average_nonneg fun _ ↦ norm_nonneg _
  refine h.trans ?_
  rw [Real.coe_toNNReal _ (zero_le_one.trans (le_max_left _ _)), mul_add]
  exact add_le_add (le_mul_of_one_le_left (by positivity) (le_max_left _ _))
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hA)

end Mollification

end CompatibleCouple

end TauCeti
