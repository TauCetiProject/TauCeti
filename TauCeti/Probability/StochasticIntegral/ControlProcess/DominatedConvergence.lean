/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.TendstoUcp
public import TauCeti.Probability.StochasticIntegral.ControlProcess.Integral
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import TauCeti.MeasureTheory.OuterMeasure.AE
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Probability.Process.SimpleProcess.IntegralLimit
import TauCeti.Probability.StochasticIntegral.ControlProcess.Seminorm
import TauCeti.Probability.StochasticIntegral.ControlProcess.Ucp
import TauCeti.Topology.Instances.ENNReal

/-!
# Dominated convergence for the stochastic integral

Let `A` be a control process of `X`, and let `∫ B(V, dX)` be the stochastic integral
`ContinuousLinearMap.stochIntegral` of a process `V` integrable with respect to `A`. The defining
inequality of a control process bounds the elementary integrals of simple processes. This file
extends it to all these integrands, with the same constant:
`E[sup_{t < τ} ‖∫_{(⊥, t]} B(V, dX)‖²] ≤ E[A_{τ-} ∫_{(⊥, τ)} ‖V‖² dA]` for every stopping time `τ`.

It follows that the stochastic integral satisfies an inequality of Lenglart type and the dominated
convergence theorem, for the convergence uniformly on compacts in probability. The domination and
the convergence are only required almost everywhere for the Stieltjes measures `dA`, so that the
integral depends only on the class of the integrand for these measures. The dominating process need
not be predictable.

## Main statements

* `ContinuousLinearMap.IsControlProcess.lintegral_iSup_stochIntegral_le`: the **control
  inequality** for the stochastic integral.
* `ContinuousLinearMap.IsControlProcess.measure_le_iSup_eNorm_stochIntegral_le`: an inequality of
  Lenglart type, `P(sup_{t ≤ T} ‖∫_{(⊥, t]} B(V, dX)‖ ≥ ε) ≤ η P(Ω) / ε² +
  P(A_T ∫_{(⊥, T]} ‖V‖² dA ≥ η)`.
* `ContinuousLinearMap.IsControlProcess.tendstoUcp_stochIntegral`: **dominated convergence** for
  the stochastic integral, uniformly on compacts in probability.
* `ContinuousLinearMap.IsControlProcess.tendstoUcp_stochIntegral_of_norm_le_sub`: under the same
  domination and convergence assumptions on `W n` and `V`, the integrals of processes `U n` which
  are integrable with respect to the control process and satisfy `‖U n‖ ≤ ‖W n - V‖` tend to `0`.
* `ContinuousLinearMap.IsControlProcess.stochIntegral_congr_ae`: the integrals of two processes
  which are equal `dA`-almost everywhere are indistinguishable.

The integrator `X` is assumed to have almost everywhere strongly measurable values and almost surely
right-continuous paths, the space `G` in which the integrals take values is assumed to be complete,
and the measure is assumed to be finite.

## References

* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982, §24.
* S. He, J. Wang, J. Yan, *Semimartingale Theory and Stochastic Calculus*, Science Press and CRC
  Press, 1992, Chapter IX, §4.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: files
`BrownianMotion/Integral/Properties.lean` (declaration `lintegral_iSup_stochIntegral_le`) and
`BrownianMotion/Integral/Lenglart.lean` (declarations `measure_le_iSup_stochIntegral_le` and
`tendstoUcp_stochIntegral`), by Rémy Degenne.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal Topology TauCeti.SimpleProcess

namespace ContinuousLinearMap.IsControlProcess

variable {ι Ω E F G : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [SecondCountableTopology ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  {B : E →L[ℝ] F →L[ℝ] G} {X : ι → Ω → F} {A : ι → Ω → ℝ} {V V₁ V₂ : ι → Ω → E}
  {τ : Ω → WithTop ι}

/-! ### The control inequality -/

/-- **The control inequality for the stochastic integral.** If `A` is a control process of `X` and
`V` is integrable with respect to `A`, then, for every stopping time `τ`,
`E[sup_{t < τ} ‖∫_{(⊥, t]} B(V, dX)‖²] ≤ E[A_{τ-} ∫_{(⊥, τ)} ‖V‖² dA]`. The right-hand side may be
infinite. -/
theorem lintegral_iSup_stochIntegral_le (hA : B.IsControlProcess X A 𝓕 P)
    (hX : ∀ t, AEStronglyMeasurable (X t) P) (hX_rc : ∀ᵐ ω ∂P, IsRightContinuous (X · ω))
    (hV : IsControlIntegrable 𝓕 A V) (hτ : IsStoppingTime 𝓕 τ) :
    ∫⁻ ω, ⨆ (t : ι) (_ : (t : WithTop ι) < τ ω), ‖B.stochIntegral V X 𝓕 P t ω‖ₑ ^ 2 ∂P ≤
      P.controlNormSq A τ V := by
  obtain ⟨W, hW⟩ := hA.exists_isApproxSeq hV
  -- it suffices to prove the inequality at the minimum of `τ` and a localizing time
  refine lintegral_iSup_lt_sq_le_of_forall_eLpNorm_min_le
    (ae_of_all _ hW.eventually_lt_controlTime) fun k ↦ ?_
  have hρ := hτ.min (hW.isStoppingTime_controlTime k)
  have hV_meas : StronglyMeasurable (uncurry V) :=
    hV.isStronglyPredictable.stronglyMeasurable_uncurry.mono 𝓕.predictable_le_prod
  -- the control inequality is the maximal inequality in `L²` for the measure `ν`
  obtain ⟨ν, hν⟩ := Measure.exists_lintegral_eq_lintegral_leftValue_mul (P := P)
    (fun t ↦ (hA.adapted t).mono (𝓕.le t) le_rfl) hA.monotone hA.isRightContinuous hρ.measurable'
  have h_max (U : SimpleProcess E 𝓕) :
      eLpNorm (fun ω ↦ ⨆ t ∈ {t : ι | (t : WithTop ι) < min (τ ω) (controlTime A V k ω)},
        ‖(U ●[B] X) t ω‖ₑ) 2 P ≤ eLpNorm (uncurry ⇑U) 2 ν := by
    rw [← ENNReal.pow_le_pow_left_iff two_ne_zero,
      Measure.eLpNorm_two_sq_eq_controlNormSq hν U.stronglyMeasurable_uncurry]
    exact hA.eLpNorm_iSup_integral_sq_le hX hX_rc U hρ
  have h_lim : Tendsto (fun n ↦ eLpNorm (uncurry ⇑(W n) - uncurry V) 2 ν) atTop (𝓝 0) := by
    have h : Tendsto (fun n ↦ P.controlNormSq A (fun ω ↦ min (τ ω) (controlTime A V k ω))
        (⇑(W n) - V)) atTop (𝓝 0) :=
      (hW.tendsto_controlNormSq k).controlNormSq_of_le (ae_of_all _ fun ω ↦ min_le_right _ _)
    exact (ENNReal.tendsto_pow_nhds_zero_iff two_ne_zero).1 <| h.congr fun n ↦
      (Measure.eLpNorm_two_sq_eq_controlNormSq hν (V := ⇑(W n) - V)
        ((W n).stronglyMeasurable_uncurry.sub hV_meas)).symm
  have h := SimpleProcess.eLpNorm_iSup_le_of_tendsto_integral one_le_two h_max h_lim
    ((hW.ae_tendsto_stochIntegral hX hX_rc).mono fun ω hω t _ ↦ hω t)
  refine (pow_le_pow_left h 2).trans ?_
  rw [Measure.eLpNorm_two_sq_eq_controlNormSq hν hV_meas]
  exact Measure.controlNormSq_mono_right (ae_of_all _ fun ω ↦ min_le_left _ _) _

/-! ### The inequality of Lenglart type and dominated convergence -/

/-- **An inequality of Lenglart type for the stochastic integral.** If `A` is a control process of
`X` and `V` is integrable with respect to `A`, then, for `0 < ε < ∞`,
`P(sup_{t ≤ T} ‖∫_{(⊥, t]} B(V, dX)‖ ≥ ε) ≤ η P(Ω) / ε² + P(A_T ∫_{(⊥, T]} ‖V‖² dA ≥ η)`. -/
theorem measure_le_iSup_eNorm_stochIntegral_le (hA : B.IsControlProcess X A 𝓕 P)
    (hX : ∀ t, AEStronglyMeasurable (X t) P) (hX_rc : ∀ᵐ ω ∂P, IsRightContinuous (X · ω))
    (hV : IsControlIntegrable 𝓕 A V) (T : ι) {ε : ℝ≥0∞} (hε : ε ≠ 0) (hε_top : ε ≠ ∞) (η : ℝ≥0∞) :
    P {ω | ε ≤ ⨆ t ≤ T, ‖B.stochIntegral V X 𝓕 P t ω‖ₑ} ≤
      η * P univ / ε ^ 2 + P {ω | η ≤ ENNReal.ofReal (A T ω) *
        ∫⁻ s in Ioc ⊥ T, ‖V s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (A · ω))} :=
  hA.adapted.measure_le_iSup_eNorm_le_of_lintegral_iSup_le hA.monotone hA.isRightContinuous
    hV.isStronglyPredictable.isStronglyProgressive hV.lintegral_ne_top
    (fun t ↦ (aestronglyMeasurable_stochIntegral hX t).eNorm)
    ((ae_isRightContinuous_stochIntegral hX hX_rc).mono fun _ hω ↦
      hω.continuous_comp continuous_eNorm)
    (hA.lintegral_iSup_stochIntegral_le hX hX_rc hV) T hε hε_top η

/-- **Domination by the differences.** Assume the domination and convergence hypotheses of dominated
convergence for `W n → V` (see `tendstoUcp_stochIntegral`), but no integrability of `W n` or `V`.
Let `U n` be integrable with respect to `A` and suppose that, for almost every `ω`,
`‖U n t ω‖ ≤ ‖W n t ω - V t ω‖` for `dA(ω)`-almost every `t` and every `n`. Then the stochastic
integrals of `U n` tend to `0` uniformly on compacts in probability. Neither `W n` nor `V` need be
predictable. -/
theorem tendstoUcp_stochIntegral_of_norm_le_sub (hA : B.IsControlProcess X A 𝓕 P)
    (hX : ∀ t, AEStronglyMeasurable (X t) P) (hX_rc : ∀ᵐ ω ∂P, IsRightContinuous (X · ω))
    {W U : ℕ → ι → Ω → E} {Φ : ι → Ω → ℝ} (hU : ∀ n, IsControlIntegrable 𝓕 A (U n))
    (hΦ : ∀ T, ∀ᵐ ω ∂P, ∫⁻ s in Ioc ⊥ T, ‖Φ s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (A · ω)) ≠ ∞)
    (h_le : ∀ T, ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      ∀ᵐ t ∂(stieltjesMeasureOfMono (A · ω)).restrict (Ioc ⊥ T), ‖W n t ω‖ ≤ Φ t ω)
    (h_lim : ∀ᵐ ω ∂P, ∀ᵐ t ∂(stieltjesMeasureOfMono (A · ω)),
      Tendsto (W · t ω) atTop (𝓝 (V t ω)))
    (hUW : ∀ᵐ ω ∂P, ∀ᵐ t ∂(stieltjesMeasureOfMono (A · ω)), ∀ n,
      ‖U n t ω‖ ≤ ‖W n t ω - V t ω‖) :
    TendstoUcp P (fun n ↦ B.stochIntegral (U n) X 𝓕 P) 0 := by
  refine tendstoUcp_iff.2 fun T ε hε ↦ ?_
  simp only [Pi.zero_apply, sub_zero]
  refine hA.adapted.tendsto_measure_le_iSup_eNorm_of_lintegral_iSup_le_of_ae_tendsto hA.monotone
    hA.isRightContinuous (fun n ↦ (hU n).isStronglyPredictable.isStronglyProgressive)
    (fun n ↦ (hU n).lintegral_ne_top) (fun n t ↦ (aestronglyMeasurable_stochIntegral hX t).eNorm)
    (fun n ↦ (ae_isRightContinuous_stochIntegral hX hX_rc).mono fun _ hω ↦
      hω.continuous_comp continuous_eNorm)
    (fun n ↦ hA.lintegral_iSup_stochIntegral_le hX hX_rc (hU n)) ?_ hε.ne'
  filter_upwards [hΦ T, h_le T, h_lim, hUW] with ω hω_fin hω_le hω_lim hω_UW
  replace hω_lim := ae_restrict_of_ae (s := Ioc ⊥ T) hω_lim
  replace hω_UW := ae_restrict_of_ae (s := Ioc ⊥ T) hω_UW
  -- the limit is dominated by `Φ` as well, so that the differences are dominated by `2 Φ`
  have hV_le : ∀ᵐ t ∂(stieltjesMeasureOfMono (A · ω)).restrict (Ioc ⊥ T), ‖V t ω‖ ≤ Φ t ω :=
    ae_le_of_tendsto_of_tendsto_of_frequently (F₁ := fun n t ↦ ‖W n t ω‖) (F₂ := fun _ t ↦ Φ t ω)
      (hω_lim.mono fun _ h ↦ h.norm) (.of_forall fun _ ↦ tendsto_const_nhds) hω_le.frequently
  refine tendsto_lintegral_eNorm_sq_of_dominated_convergence (φ := fun t ↦ 2 * Φ t ω) ?_
    (hω_le.mono fun n hn ↦ ?_) ((hω_lim.and hω_UW).mono fun t ⟨ht, htU⟩ ↦ ?_)
  · simp only [eNorm_mul, mul_pow]
    rw [lintegral_const_mul' _ _ (by finiteness)]
    exact ENNReal.mul_ne_top (by finiteness) hω_fin
  · filter_upwards [hn, hV_le, hω_UW] with t ht ht' htU
    exact (htU n).trans <| (norm_sub_le _ _).trans <| (add_le_add ht ht').trans_eq (two_mul _).symm
  · refine squeeze_zero_norm htU ?_
    simpa using (ht.sub_const (V t ω)).norm

/-- **Dominated convergence for the stochastic integral, uniformly on compacts in probability.** Let
`A` be a control process of `X`, and let `W n` and `V` be integrable with respect to `A`. Let `Φ` be
a real process with `∫_{(⊥, T]} ‖Φ‖² dA` almost surely finite for every `T`; it need not be
predictable, nor measurable. Suppose that, for almost every `ω`, `W n t ω → V t ω` for
`dA(ω)`-almost every `t`. Suppose also that, for every `T` and almost every `ω`, for `n` large
enough, `‖W n t ω‖ ≤ Φ t ω` for `dA(ω)`-almost every `t` in `(⊥, T]`; how large `n` must be may
depend on `T` and `ω`. Then the stochastic integrals of `W n` converge to that of `V` uniformly on
compacts in probability. The measure `dA(ω)` gives no mass to `⊥`, so nothing is assumed at the time
`⊥`. -/
theorem tendstoUcp_stochIntegral (hA : B.IsControlProcess X A 𝓕 P)
    (hX : ∀ t, AEStronglyMeasurable (X t) P) (hX_rc : ∀ᵐ ω ∂P, IsRightContinuous (X · ω))
    {W : ℕ → ι → Ω → E} {Φ : ι → Ω → ℝ} (hW : ∀ n, IsControlIntegrable 𝓕 A (W n))
    (hV : IsControlIntegrable 𝓕 A V)
    (hΦ : ∀ T, ∀ᵐ ω ∂P, ∫⁻ s in Ioc ⊥ T, ‖Φ s ω‖ₑ ^ 2 ∂(stieltjesMeasureOfMono (A · ω)) ≠ ∞)
    (h_le : ∀ T, ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      ∀ᵐ t ∂(stieltjesMeasureOfMono (A · ω)).restrict (Ioc ⊥ T), ‖W n t ω‖ ≤ Φ t ω)
    (h_lim : ∀ᵐ ω ∂P, ∀ᵐ t ∂(stieltjesMeasureOfMono (A · ω)),
      Tendsto (W · t ω) atTop (𝓝 (V t ω))) :
    TendstoUcp P (fun n ↦ B.stochIntegral (W n) X 𝓕 P) (B.stochIntegral V X 𝓕 P) := by
  have hU (n : ℕ) : IsControlIntegrable 𝓕 A (W n - V) := (hW n).sub hV
  suffices h : TendstoUcp P (fun n ↦ B.stochIntegral (W n - V) X 𝓕 P) 0 by
    have h' := (h.congr fun n ↦ hA.stochIntegral_sub hX hX_rc (hW n) hV).add
      (tendstoUcp_const (P := P) (B.stochIntegral V X 𝓕 P))
    simpa only [sub_add_cancel, zero_add] using h'
  exact hA.tendstoUcp_stochIntegral_of_norm_le_sub hX hX_rc hU hΦ h_le h_lim
    (ae_of_all _ fun _ ↦ ae_of_all _ fun _ _ ↦ le_rfl)

/-- **The stochastic integral depends only on the class of the integrand**: if `V₁` and `V₂` are
integrable with respect to a control process `A` of `X` and if, for almost every `ω`, they are equal
at `dA(ω)`-almost every time, then their stochastic integrals are indistinguishable. -/
theorem stochIntegral_congr_ae (hA : B.IsControlProcess X A 𝓕 P)
    (hX : ∀ t, AEStronglyMeasurable (X t) P) (hX_rc : ∀ᵐ ω ∂P, IsRightContinuous (X · ω))
    (hV₁ : IsControlIntegrable 𝓕 A V₁) (hV₂ : IsControlIntegrable 𝓕 A V₂)
    (h : ∀ᵐ ω ∂P, ∀ᵐ t ∂(stieltjesMeasureOfMono (A · ω)), V₁ t ω = V₂ t ω) :
    B.stochIntegral V₁ X 𝓕 P ≡ᵐ[P] B.stochIntegral V₂ X 𝓕 P :=
  (tendstoUcp_const _).indist <|
    hA.tendstoUcp_stochIntegral hX hX_rc (W := fun _ ↦ V₁) (fun _ ↦ hV₁) hV₂
      (fun T ↦ ae_of_all _ fun ω ↦ hV₁.norm.lintegral_ne_top ω T)
      (fun _ ↦ ae_of_all _ fun _ ↦ .of_forall fun _ ↦ ae_of_all _ fun _ ↦ le_rfl) <|
      h.mono fun _ hω ↦ hω.mono fun _ ht ↦ ht ▸ tendsto_const_nhds

end ContinuousLinearMap.IsControlProcess
