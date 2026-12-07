/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.KFunctional
public import TauCeti.Analysis.Sobolev.GraphStep.WholeSpace
public import TauCeti.MeasureTheory.Function.Lp.Translation
import TauCeti.Analysis.Calculus.BumpFunction.Normed
import TauCeti.Analysis.Calculus.BumpFunction.Rescale
import TauCeti.Analysis.Convolution.Oscillation
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Normed.Interpolation.RealMethod.Contraction
import TauCeti.Analysis.Sobolev.GraphStep.Translation
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Basic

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
`1 ≤ p ≤ ∞` and every Banach space `F`. Integrated against `‖h‖ ^ -(d + s p)`, this bound gives
the continuous inclusion of the real interpolation space in the fractional Sobolev space,
`TauCeti.FractionalSobolev.ofKMethod`.

Conversely, for `p < ∞` the `K`-functional is bounded by the average translation modulus at the
same scale: there is a constant `B` with

`K(t, f) ≤ B (t ‖f‖ₚ + ⨍_{B(0, t)} ‖f(· + h) - f‖ₚ dh)`

for all `t > 0` (`TauCeti.CompatibleCouple.exists_kFunctional_lpWeakDerivStep_le_setAverage`). The
decomposition is given by mollification at scale `t`: both the mollification error and `t` times
the derivative of the mollification are bounded by the average translation modulus
(`HasCompactSupport.eLpNorm_convolution_sub_le_lintegral`,
`HasCompactSupport.eLpNorm_fderiv_convolution_left_le_lintegral`). This is the estimate that
identifies the real interpolation space with the fractional Sobolev space in the other direction.

## References

* J. Bergh and J. Löfström, *Interpolation Spaces. An Introduction*, Grundlehren 223, Springer,
  1976, §3.1 (the `K`-functional).
* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Grundlehren 303, Springer, 1993,
  Chapter 6 (the `K`-functional of `(Lᵖ, W^{r,p})` and the modulus of smoothness).
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces, Volume I*,
  Springer, 2016, Chapter 2 (Banach-valued fractional Sobolev spaces) and Appendix C (the real
  method).
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace Metric Set ContinuousLinearMap
open scoped Convolution ENNReal NNReal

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
/-- The integral `∫_{B(0, t)} ‖f(· + h) - f‖ₚ dh` of the translation increments of `f ∈ Lᵖ` is
finite. -/
private theorem setLIntegral_eNorm_translateLp_sub_ne_top (f : Lp F p μ) (t : ℝ) :
    ∫⁻ h in ball (0 : E) t, ‖μ.translateLp p h f - f‖ₑ ∂μ ≠ ∞ := by
  refine ne_top_of_le_ne_top (b := ∫⁻ _ in ball (0 : E) t, 2 * ‖f‖ₑ ∂μ) ?_
    (setLIntegral_mono measurable_const fun h _ ↦ ?_)
  · rw [setLIntegral_const]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top eNorm_ne_top)
      measure_ball_lt_top.ne
  · refine eNorm_sub_le.trans_eq ?_
    rw [LinearIsometryEquiv.eNorm_map, two_mul]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace F] in
/-- A kernel supported in `B(0, t)` and bounded by `c` integrates the translation increments of
`f ∈ Lᵖ` to at most `c ∫_{B(0, t)} ‖f(· + h) - f‖ₚ dh`. -/
private theorem lintegral_eNorm_mul_eLpNorm_sub_le {G : Type*} [NormedAddCommGroup G] {k : E → G}
    {t c : ℝ} (hkt : Function.support k ⊆ ball 0 t) (hkc : ∀ y, ‖k y‖ ≤ c) (f : Lp F p μ) :
    ∫⁻ y, ‖k y‖ₑ * eLpNorm (fun x ↦ f (x + y) - f x) p μ ∂μ ≤
      ENNReal.ofReal c * ∫⁻ h in ball (0 : E) t, ‖μ.translateLp p h f - f‖ₑ ∂μ := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator measurableSet_ball]
  refine lintegral_mono fun y ↦ ?_
  rw [← Measure.enorm_translateLp_sub]
  by_cases hy : y ∈ ball (0 : E) t
  · rw [indicator_of_mem hy, ← ofReal_norm]
    gcongr
    exact hkc y
  · rw [indicator_of_notMem hy, Function.notMem_support.1 fun h ↦ hy (hkt h), eNorm_zero,
      zero_mul]

/-- **Mollification at scale `t`.** Let `φ` be a smooth bump of outer radius less than `t`, such
that its normalization and the derivative of its normalization are bounded by `c₀` and `c₁`.
Mollifying `f ∈ Lᵖ` by `φ` gives an element `w` of `W^{1,p}` with `‖f - w‖ₚ ≤ c₀ A`,
`‖w‖ₚ ≤ ‖f‖ₚ` and `‖Dw‖ₚ ≤ c₁ A`, where `A = ∫_{B(0, t)} ‖f(· + h) - f‖ₚ dh`. -/
private theorem exists_weakDerivStep_mollification (hp : p ≠ ∞) (φ : ContDiffBump (0 : E))
    {t c₀ c₁ : ℝ} (ht : φ.rOut < t) (hc₀ : ∀ y, ‖φ.normed μ y‖ ≤ c₀)
    (hc₁ : ∀ y, ‖fderiv ℝ (φ.normed μ) y‖ ≤ c₁) (f : Lp F p μ) :
    ∃ w : WeakDerivStep μ ⊤ p (ContinuousLinearMap.id ℝ (Lp F p (μ.restrict (⊤ : Opens E)))),
      ‖f - WeakDerivStep.topBaseL _ w‖ ≤
          c₀ * (∫⁻ h in ball (0 : E) t, ‖μ.translateLp p h f - f‖ₑ ∂μ).toReal ∧
        ‖WeakDerivStep.prev _ w‖ ≤ ‖f‖ ∧
        ‖WeakDerivStep.weakFDeriv _ w‖ ≤
          c₁ * (∫⁻ h in ball (0 : E) t, ‖μ.translateLp p h f - f‖ₑ ∂μ).toReal := by
  set ρ := φ.normed μ
  set A := ∫⁻ h in ball (0 : E) t, ‖μ.translateLp p h f - f‖ₑ ∂μ
  have hA := setLIntegral_eNorm_translateLp_sub_ne_top f t
  have hρc : HasCompactSupport ρ := φ.hasCompactSupport_normed
  have hρ : ContDiff ℝ 1 ρ := φ.contDiff_normed
  have hf : LocallyIntegrable f μ := (Lp.memLp f).locallyIntegrable Fact.out
  have htsupp : tsupport ρ ⊆ ball 0 t := by
    rw [φ.tsupport_normed_eq]
    exact closedBall_subset_ball ht
  set g := ρ ⋆[lsmul ℝ ℝ, μ] (f : E → F)
  have hd (x : E) := hρc.hasFDerivAt_convolution_left (lsmul ℝ ℝ) hρ hf x
  -- The mollification error and the derivative of the mollification are bounded by `A`.
  have hval : eLpNorm (fun x ↦ g x - f x) p μ ≤ ENNReal.ofReal c₀ * A := by
    have h := hρc.eLpNorm_convolution_sub_le_lintegral φ.continuous_normed (C := 1)
      (L := (lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F)) (fun a b ↦ by simp [norm_smul]) hf Fact.out hp
    simp only [ρ, φ.integral_normed, lsmul_apply, one_smul, ENNReal.coe_one, one_mul] at h
    exact h.trans (lintegral_eNorm_mul_eLpNorm_sub_le ((subset_tsupport _).trans htsupp) hc₀ f)
  have hder : eLpNorm (fderiv ℝ g) p μ ≤ ENNReal.ofReal c₁ * A :=
    (hρc.eLpNorm_fderiv_convolution_left_le_lintegral hρ hf Fact.out hp).trans
      (lintegral_eNorm_mul_eLpNorm_sub_le ((support_fderiv_subset ℝ).trans htsupp) hc₁ f)
  -- The mollification is the field of an element `w` of `W^{1,p}`.
  have hρi : Integrable ρ μ := hρ.continuous.integrable_of_hasCompactSupport hρc
  have hρ'i : Integrable (fderiv ℝ ρ) μ :=
    (hρ.continuous_fderiv one_ne_zero).integrable_of_hasCompactSupport (hρc.fderiv ℝ)
  have hDg : fderiv ℝ g = fderiv ℝ ρ ⋆[(lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F).precompL E, μ] f :=
    funext fun x ↦ (hd x).fderiv
  obtain ⟨w, hw, hwD⟩ := WeakDerivStep.exists_prev_ae_eq_and_weakFDeriv_ae_eq_of_differentiableOn
    (mu := μ) (Omega := ⊤) (p := p) (g := g) (fun x _ ↦ (hd x).differentiableAt)
    (by simpa using hρi.memLp_convolution (lsmul ℝ ℝ) (Lp.memLp f) Fact.out)
    (by simpa [hDg] using hρ'i.memLp_convolution ((lsmul ℝ ℝ).precompL E) (Lp.memLp f) Fact.out)
  have hA' (c : ℝ) : ENNReal.ofReal c * A ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA
  refine ⟨w, ?_, ?_, ?_⟩
  · have hdiff : f - WeakDerivStep.topBaseL _ w =ᵐ[μ] -fun x ↦ g x - f x := by
      filter_upwards [Lp.coeFn_sub f (WeakDerivStep.topBaseL _ w),
        hw.filter_mono Measure.ae_le_ae_restrict_coe_opens_top] with x hx hwx
      rw [hx, Pi.sub_apply, WeakDerivStep.coeFn_topBaseL, ContinuousLinearMap.id_apply, hwx,
        Pi.neg_apply, neg_sub]
    rw [Lp.norm_def, eLpNorm_congr_ae hdiff, eLpNorm_neg]
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal ((norm_nonneg _).trans (hc₀ 0))] using
      ENNReal.toReal_mono (hA' _) hval
  · rw [Lp.norm_def, eLpNorm_congr_ae hw, Measure.restrict_coe_opens_top, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
      (eLpNorm_normed_convolution_le hp φ (Lp.memLp f))
  · rw [Lp.norm_def, eLpNorm_congr_ae hwD, Measure.restrict_coe_opens_top]
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal ((norm_nonneg _).trans (hc₁ 0))] using
      ENNReal.toReal_mono (hA' _) hder

omit [CompleteSpace F] in
/-- The integral of the translation increments of `f ∈ Lᵖ` over `B(0, t)` is `μ(B(0, t))` times
their average, and `μ(B(0, t)) = t ^ d μ(B(0, 1))`. -/
private theorem toReal_setLIntegral_eNorm_translateLp_sub (hp : p ≠ ∞) (f : Lp F p μ) {t : ℝ}
    (ht : 0 < t) :
    (∫⁻ h in ball (0 : E) t, ‖μ.translateLp p h f - f‖ₑ ∂μ).toReal =
      t ^ Module.finrank ℝ E * μ.real (ball (0 : E) 1) *
        ⨍ h in ball (0 : E) t, ‖μ.translateLp p h f - f‖ ∂μ := by
  have hτ : Continuous fun h : E ↦ μ.translateLp p h f - f :=
    (Measure.continuous_translateLp hp f).sub continuous_const
  have hball : μ.real (ball (0 : E) t) = t ^ Module.finrank ℝ E * μ.real (ball (0 : E) 1) := by
    rw [measureReal_def, Measure.addHaar_ball_of_pos μ 0 ht, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), measureReal_def]
  have hpos : μ.real (ball (0 : E) t) ≠ 0 :=
    (ENNReal.toReal_pos (measure_ball_pos μ 0 ht).ne' measure_ball_lt_top.ne).ne'
  rw [setAverage_eq, smul_eq_mul, integral_norm_eq_lintegral_eNorm hτ.aestronglyMeasurable,
    ← hball, ← mul_assoc, mul_inv_cancel₀ hpos, one_mul]

/-- A decomposition `f = (f - w) + w` with `‖w‖ₚ ≤ ‖f‖ₚ` bounds the `K`-functional of
`(Lᵖ, W^{1,p})` by `‖f - w‖ₚ + t ‖f‖ₚ + t ‖Dw‖ₚ`. -/
private theorem kFunctional_lpWeakDerivStep_le_of_norm_prev_le {t a b : ℝ} (ht : 0 ≤ t)
    (f : Lp F p μ)
    (w : WeakDerivStep μ ⊤ p (ContinuousLinearMap.id ℝ (Lp F p (μ.restrict (⊤ : Opens E)))))
    (hfw : ‖f - WeakDerivStep.topBaseL _ w‖ ≤ a) (hw : ‖WeakDerivStep.prev _ w‖ ≤ ‖f‖)
    (hDw : t * ‖WeakDerivStep.weakFDeriv _ w‖ ≤ b) :
    (lpWeakDerivStep F μ p).kFunctional t ((lpWeakDerivStep F μ p).fstToSum f) ≤
      a + t * ‖f‖ + b := by
  rw [kFunctional_lpWeakDerivStep_fstToSum ht]
  refine (ciInf_le ⟨0, by rintro _ ⟨v, rfl⟩; positivity⟩ w).trans ?_
  have := mul_le_mul_of_nonneg_left (WeakDerivStep.norm_le_norm_prev_add_norm_weakFDeriv _ w) ht
  nlinarith [mul_le_mul_of_nonneg_left hw ht]

/-- **The `K`-functional is bounded by the average translation modulus.** On the whole space with
an additive Haar measure and for `1 ≤ p < ∞`, there is a constant `B` such that for every
`f ∈ Lᵖ(μ; F)` and every `t > 0`,

`K(t, f) ≤ B (t ‖f‖ₚ + ⨍_{B(0, t)} ‖f(· + h) - f‖ₚ dh)`

for the couple `(Lᵖ, W^{1,p})`. This is the converse of
`TauCeti.CompatibleCouple.norm_translateLp_sub_le_kFunctional_lpWeakDerivStep`: mollifying `f` at
scale `t` gives the decomposition. -/
theorem exists_kFunctional_lpWeakDerivStep_le_setAverage (hp : p ≠ ∞) :
    ∃ B : ℝ≥0, ∀ (f : Lp F p μ) {t : ℝ}, 0 < t →
      (lpWeakDerivStep F μ p).kFunctional t ((lpWeakDerivStep F μ p).fstToSum f) ≤
        B * (t * ‖f‖ + ⨍ h in ball (0 : E) t, ‖μ.translateLp p h f - f‖ ∂μ) := by
  -- A fixed bump `ψ` of radii `1 / 4` and `1 / 2` and a bound on the derivative of its
  -- normalization. The mollifier at scale `t` is its rescaling by `t`.
  let ψ : ContDiffBump (0 : E) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  obtain ⟨M₁, hM₁⟩ := ((ψ.contDiff_normed (μ := μ) (n := 1)).continuous_fderiv
    one_ne_zero).bounded_above_of_compact_support (ψ.hasCompactSupport_normed.fderiv ℝ)
  have hM₁0 : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ 0)
  set V₁ := μ.real (ball (0 : E) 1) with hV₁_def
  have hW₁ : 0 < μ.real (closedBall (0 : E) 1) :=
    ENNReal.toReal_pos (measure_closedBall_pos μ 0 one_pos).ne' measure_closedBall_lt_top.ne
  set M₀ := 4 ^ Module.finrank ℝ E / μ.real (closedBall (0 : E) 1)
  have hM₀0 : 0 ≤ M₀ := by positivity
  refine ⟨(1 + (M₀ + M₁) * V₁).toNNReal, fun f t ht ↦ ?_⟩
  let φ : ContDiffBump (0 : E) := ⟨t / 4, t / 2, by positivity, by linarith⟩
  have hratio : φ.rOut / φ.rIn = ψ.rOut / ψ.rIn := by
    simp only [φ, ψ]
    field_simp
  have hc : ψ.rIn / φ.rIn = t⁻¹ := by
    simp only [φ, ψ]
    field_simp
  obtain ⟨w, hval, hprev, hder⟩ := exists_weakDerivStep_mollification hp φ
    (by simp only [φ]; linarith : φ.rOut < t)
    (φ.norm_normed_le μ 2 (by simp only [φ]; linarith))
    (fun y ↦ hc ▸ φ.norm_fderiv_normed_le_of_rOut_div_rIn_eq ψ hratio hM₁ y) f
  set Avg := ⨍ h in ball (0 : E) t, ‖μ.translateLp p h f - f‖ ∂μ with hAvg_def
  have hAvg0 : 0 ≤ Avg := by
    rw [hAvg_def, setAverage_eq]
    exact smul_nonneg (inv_nonneg.2 measureReal_nonneg) (integral_nonneg fun _ ↦ norm_nonneg _)
  rw [toReal_setLIntegral_eNorm_translateLp_sub hp f ht, ← hAvg_def, ← hV₁_def] at hval hder
  have ht0 : t ≠ 0 := ht.ne'
  have hfw : ‖f - WeakDerivStep.topBaseL _ w‖ ≤ M₀ * V₁ * Avg :=
    hval.trans_eq (by
      simp only [φ, M₀]
      rw [Real.rpow_neg (by positivity), Real.rpow_natCast, show (4 : ℝ) = 2 * 2 by norm_num,
        mul_pow, div_pow]
      field_simp)
  have hDw : t * ‖WeakDerivStep.weakFDeriv _ w‖ ≤ M₁ * V₁ * Avg :=
    (mul_le_mul_of_nonneg_left hder ht.le).trans_eq (by
      rw [inv_pow, pow_succ]
      field_simp)
  refine (kFunctional_lpWeakDerivStep_le_of_norm_prev_le ht.le f w hfw hprev hDw).trans ?_
  rw [Real.coe_toNNReal _ (by positivity)]
  have hV₁ : 0 ≤ V₁ := measureReal_nonneg
  nlinarith [mul_nonneg (mul_nonneg (add_nonneg hM₀0 hM₁0) hV₁) (mul_nonneg ht.le (norm_nonneg f))]

end Mollification

end CompatibleCouple

end TauCeti
