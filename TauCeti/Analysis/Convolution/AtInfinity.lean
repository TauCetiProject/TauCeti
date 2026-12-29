/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Convolution.Young
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Lp.Exhaustion

/-!
# Limits of convolutions at infinity

`MeasureTheory.tendsto_convolution_lsmul_atTop` gives the limit of the convolution of a
Lebesgue-integrable scalar kernel and an essentially bounded function with a limit at positive
infinity. The convolution acts by `ContinuousLinearMap.lsmul`, and a kernel of mass one
preserves the limit. This applies to fixed-bandwidth smoothing, such as the squared-sinc
smoothing of Delange's model.

`MeasureTheory.tendsto_posConvolution_lsmul_atTop` is the same limit for the convolution on
`(0, ∞)`, where only the values of the kernel and of the function on `(0, ∞)` enter.

`MeasureTheory.MemLp.tendsto_convolution_cobounded` says that the convolution of `f ∈ Lᵖ` and
`g ∈ Lᵠ`, for finite conjugate exponents, tends to zero at infinity. Up to a reflection this
convolution pairs `f` with the translates of `g`, so translates escaping to infinity converge
weakly to zero. Up to an error which is small in norm, both functions live on a fixed ball, and
far away the translated ball misses the other one. The exponents must be finite: for `p = 1` and
`q = ∞`, take `g` constant.
-/

public section

open Filter Metric Set
open scoped Convolution ENNReal Topology

namespace MeasureTheory

/-- Convolving an essentially bounded function with an integrable scalar kernel preserves its
limit at positive infinity up to multiplication by the kernel's integral. -/
theorem tendsto_convolution_lsmul_atTop {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace 𝕜 E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E] {K : ℝ → 𝕜}
    {f : ℝ → E} {c : E} {M : ℝ} (hK : Integrable K) (hf : AEStronglyMeasurable f volume)
    (hM : ∀ᵐ t ∂volume, ‖f t‖ ≤ M) (hc : Tendsto f atTop (𝓝 c)) :
    Tendsto (K ⋆[ContinuousLinearMap.lsmul ℝ 𝕜, volume] f) atTop (𝓝 ((∫ t, K t) • c)) := by
  have hlim : ∀ t : ℝ, Tendsto (fun x : ℝ ↦ K t • f (x - t)) atTop (𝓝 (K t • c)) := by
    intro t
    have hshift : Tendsto (fun x : ℝ ↦ x - t) atTop atTop := by
      simpa only [id_eq, sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-t) tendsto_id
    exact (hc.comp hshift).const_smul (K t)
  have htranslate (x : ℝ) :=
    (volume.measurePreserving_sub_left x).quasiMeasurePreserving
  have hmeas (x : ℝ) : AEStronglyMeasurable (fun t : ℝ ↦ K t • f (x - t)) volume :=
    hK.aestronglyMeasurable.smul (hf.comp_quasiMeasurePreserving (htranslate x))
  have hbound (x : ℝ) : ∀ᵐ t ∂volume, ‖K t • f (x - t)‖ ≤ ‖K t‖ * M := by
    filter_upwards [(htranslate x).ae hM] with t ht
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left ht (norm_nonneg _)
  have h := tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖K t‖ * M)
    (.of_forall hmeas) (.of_forall hbound) (hK.norm.mul_const M) (.of_forall hlim)
  rw [integral_smul_const] at h
  exact h.congr fun x ↦ by simp only [convolution_def, ContinuousLinearMap.lsmul_apply]

/-- Convolving on `(0, ∞)` a function that is essentially bounded there with an integrable scalar
kernel preserves its limit at infinity up to multiplication by the integral of the kernel over
`(0, ∞)`. -/
theorem tendsto_posConvolution_lsmul_atTop {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace 𝕜 E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E] {K : ℝ → 𝕜}
    {f : ℝ → E} {c : E} {M : ℝ} (hK : IntegrableOn K (Ioi 0))
    (hf : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hM : ∀ᵐ t ∂volume.restrict (Ioi 0), ‖f t‖ ≤ M) (hc : Tendsto f atTop (𝓝 c)) :
    Tendsto (posConvolution K f (ContinuousLinearMap.lsmul ℝ 𝕜)) atTop
      (𝓝 ((∫ t in Ioi 0, K t) • c)) := by
  rw [posConvolution_eq_convolution_indicator _ _ _ volume, ← integral_indicator measurableSet_Ioi]
  refine tendsto_convolution_lsmul_atTop (M := max M 0) (hK.integrable_indicator measurableSet_Ioi)
    ((aestronglyMeasurable_indicator_iff measurableSet_Ioi).2 hf) ?_ (hc.congr' ?_)
  · filter_upwards [(ae_restrict_iff' measurableSet_Ioi).1 hM] with t ht
    by_cases h : t ∈ Ioi (0 : ℝ)
    · simpa only [indicator_of_mem h] using (ht h).trans (le_max_left M 0)
    · simp [indicator_of_notMem h]
  · filter_upwards [eventually_gt_atTop 0] with t ht using (indicator_of_mem ht f).symm

section HolderConjugate

variable {𝕜 G E E' F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsAddLeftInvariant] [μ.IsNegInvariant] {p q : ℝ≥0∞} [p.HolderConjugate q]
  (L : E →L[𝕜] E' →L[𝕜] F) {f : G → E} {g : G → E'}

/-- For `‖x‖ > 2r`, the convolution `f ⋆[L] g` at `x` only sees `f` or `g` outside the ball of
radius `r`: for every `t`, either `t` or `x - t` lies outside this ball. Hölder's inequality then
bounds it by the errors of cutting `f` and `g` off to the ball. -/
private theorem enorm_convolution_le_of_two_mul_lt_norm (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) {r : ℝ} {x : G} (hx : 2 * r < ‖x‖) :
    ‖(f ⋆[L, μ] g) x‖ₑ ≤
      ‖L‖ₑ * (eLpNorm ((closedBall 0 r).indicator f - f) p μ * eLpNorm g q μ +
        eLpNorm f p μ * eLpNorm ((closedBall 0 r).indicator g - g) q μ) := by
  set f' := (closedBall 0 r).indicator f - f
  set g' := (closedBall 0 r).indicator g - g
  have hf' : AEStronglyMeasurable f' μ := (hf.indicator measurableSet_closedBall).sub hf
  have hg' : AEStronglyMeasurable g' μ := (hg.indicator measurableSet_closedBall).sub hg
  have hmp := μ.measurePreserving_sub_left x
  have hgx : AEStronglyMeasurable (fun t ↦ g (x - t)) μ := hg.comp_measurePreserving hmp
  have hgx' : AEStronglyMeasurable (fun t ↦ g' (x - t)) μ := hg'.comp_measurePreserving hmp
  have hsplit (t : G) : ‖f t‖ₑ * ‖g (x - t)‖ₑ ≤
      ‖f' t‖ₑ * ‖g (x - t)‖ₑ + ‖f t‖ₑ * ‖g' (x - t)‖ₑ := by
    by_cases ht : t ∈ closedBall (0 : G) r
    · have hxt : x - t ∉ closedBall (0 : G) r := fun h ↦ by
        have := norm_le_norm_sub_add x t
        rw [mem_closedBall_zero_iff] at h ht
        linarith
      simp [g', hxt]
    · simp [f', ht]
  refine (enorm_convolution_le_lintegral L μ x).trans ?_
  gcongr
  calc ∫⁻ t, ‖f t‖ₑ * ‖g (x - t)‖ₑ ∂μ
      ≤ ∫⁻ t, ‖f' t‖ₑ * ‖g (x - t)‖ₑ + ‖f t‖ₑ * ‖g' (x - t)‖ₑ ∂μ := lintegral_mono hsplit
    _ = ∫⁻ t, ‖f' t‖ₑ * ‖g (x - t)‖ₑ ∂μ + ∫⁻ t, ‖f t‖ₑ * ‖g' (x - t)‖ₑ ∂μ :=
      lintegral_add_left' (hf'.eNorm.mul hgx.eNorm) _
    _ ≤ eLpNorm f' p μ * eLpNorm (fun t ↦ g (x - t)) q μ +
        eLpNorm f p μ * eLpNorm (fun t ↦ g' (x - t)) q μ :=
      add_le_add (TauCeti.lintegral_enorm_mul_enorm_le hf' hgx)
        (TauCeti.lintegral_enorm_mul_enorm_le hf hgx')
    _ = eLpNorm f' p μ * eLpNorm g q μ + eLpNorm f p μ * eLpNorm g' q μ :=
      congrArg₂ (fun a b ↦ eLpNorm f' p μ * a + eLpNorm f p μ * b)
        (eLpNorm_comp_measurePreserving hg hmp) (eLpNorm_comp_measurePreserving hg' hmp)

/-- **The convolution of `Lᵖ` and `Lᵠ` functions vanishes at infinity.** For finite conjugate
exponents `p` and `q`, `f ∈ Lᵖ` and `g ∈ Lᵠ`, the convolution `f ⋆[L] g` tends to zero at
infinity. -/
theorem MemLp.tendsto_convolution_cobounded (hp : p ≠ ∞) (hq : q ≠ ∞) (hf : MemLp f p μ)
    (hg : MemLp g q μ) : Tendsto (f ⋆[L, μ] g) (Bornology.cobounded G) (𝓝 0) := by
  have hlim : Tendsto (fun k : ℕ ↦
      ‖L‖ₑ * (eLpNorm ((closedBall 0 k).indicator f - f) p μ * eLpNorm g q μ +
        eLpNorm f p μ * eLpNorm ((closedBall 0 k).indicator g - g) q μ)) atTop (𝓝 0) := by
    have h₁ := ENNReal.Tendsto.mul_const (b := eLpNorm g q μ)
      (TauCeti.tendsto_eLpNorm_indicator_closedBall_sub hp hf 0) (.inr hg.eLpNorm_ne_top)
    have h₂ := ENNReal.Tendsto.const_mul (a := eLpNorm f p μ)
      (TauCeti.tendsto_eLpNorm_indicator_closedBall_sub hq hg 0) (.inr hf.eLpNorm_ne_top)
    simpa using ENNReal.Tendsto.const_mul (a := ‖L‖ₑ) (h₁.add h₂) (.inr eNorm_ne_top)
  rw [tendsto_zero_iff_eNorm_tendsto_zero, ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨k, hk⟩ := ((ENNReal.tendsto_nhds_zero.1 hlim) ε hε).exists
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop (2 * (k : ℝ))] with x hx
  exact (enorm_convolution_le_of_two_mul_lt_norm L hf.aestronglyMeasurable
    hg.aestronglyMeasurable hx).trans hk

end HolderConjugate

end MeasureTheory
