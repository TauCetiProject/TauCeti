/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import TauCeti.MeasureTheory.Measure.Stieltjes.Gaps
public import TauCeti.Probability.Process.LeftLimProcess
public import TauCeti.Probability.StochasticIntegral.ControlProcess.Integral
import TauCeti.Probability.StochasticIntegral.ControlProcess.Extension
import TauCeti.Probability.StochasticIntegral.Extension.ItoFormula

/-!
# Itô's formula for integrators with a control process

Let `X` be a real adapted càdlàg process which has a control process, on a finite measure space.
This file states Itô's formula for `f (X)`, with `f` of class `C²`, for the stochastic integral
`ContinuousLinearMap.stochIntegral`. It is the case of
`TauCeti.IsElementaryIntegralExtension.ae_itoFormula` in which the extension of the elementary
integral is the integral built from the control process.

## Main statements

* `ContinuousLinearMap.IsControlProcess.ae_itoFormula`: **Itô's formula**.

## References

* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982, Theorem 27.1.

## Provenance

The statement follows brownian-motion
(https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne, file
`BrownianMotion/Ito/Formula.lean` by Rémy Degenne, declaration
`IsSemimartingale.ae_itoFormula_forall`, which is stated for semimartingales. Here it is stated for
a process with a control process.
-/

public section

open MeasureTheory Filter Set TauCeti
open scoped Topology

namespace ContinuousLinearMap.IsControlProcess

variable {ι Ω : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι] [SecondCountableTopology ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ} {X A : ι → Ω → ℝ}

/-- **Itô's formula** for a real adapted càdlàg process `X` with a control process `A`. For `f` of
class `C²`, almost surely, at all times `t`,
`f (X t) = f (X ⊥) + ∫_{(⊥, t]} f' (X₋) dX + ½ ∫_{(⊥, t]} f'' (X₋) d[X] + ∑_{s ∈ (⊥, t]} R s`,
where `[X] s = (X s)² - (X ⊥)² - 2 ∫_{(⊥, s]} X₋ dX` and `R s` is the second-order Taylor remainder
of `f` between `X₋ s` and `X s`. The series converges absolutely, by
`TauCeti.IsElementaryIntegralExtension.ae_forall_summable_norm_taylorRemainder_leftLimProcess`. -/
theorem ae_itoFormula [IsFiniteMeasure P] (hA : (mul ℝ ℝ).IsControlProcess X A 𝓕 P)
    (hX : StronglyAdapted 𝓕 X) (hXc : ∀ ω, IsCadlag (X · ω)) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    ∀ᵐ ω ∂P, ∀ t : ι, f (X t ω) = f (X ⊥ ω) +
      (mul ℝ ℝ).stochIntegral (fun s ω ↦ deriv f (leftLimProcess X s ω)) X 𝓕 P t ω +
      2⁻¹ * (∫ s in Ioc ⊥ t, iteratedDeriv 2 f (leftLimProcess X s ω)
        ∂stieltjesMeasureOfMono fun s ↦ X s ω ^ 2 - X ⊥ ω ^ 2 -
          2 * (mul ℝ ℝ).stochIntegral (leftLimProcess X) X 𝓕 P s ω) +
      ∑' s : Ioc ⊥ t, (f (X s ω) - f (leftLimProcess X s ω) -
        (X s ω - leftLimProcess X s ω) * deriv f (leftLimProcess X s ω) -
        2⁻¹ * ((X s ω - leftLimProcess X s ω) ^ 2 *
          iteratedDeriv 2 f (leftLimProcess X s ω))) := by
  have hI := hA.isElementaryIntegralExtension_stochIntegral
    (fun t ↦ ((hX t).mono (𝓕.le t)).aestronglyMeasurable)
    (ae_of_all _ fun ω ↦ (hXc ω).isRightContinuous)
  have hS : ∀ V : ι → Ω → ℝ, IsStronglyPredictable 𝓕 V →
      (∀ ω t, BddAbove ((fun s ↦ ‖V s ω‖) '' Iic t)) → V ∈ {V | IsControlIntegrable 𝓕 A V} :=
    fun V hV h ↦ hV.isControlIntegrable_of_bddAbove h
  -- The two extensions used in the general formula are both the integral for the multiplication.
  have hI₁ : IsElementaryIntegralExtension (lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip X 𝓕 P
      (fun V ↦ (mul ℝ ℝ).stochIntegral V X 𝓕 P) {V | IsControlIntegrable 𝓕 A V} := by
    rw [show (lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip = mul ℝ ℝ by ext; simp]
    exact hI
  have hI₂ : IsElementaryIntegralExtension (innerSL ℝ) X 𝓕 P
      (fun V ↦ (mul ℝ ℝ).stochIntegral V X 𝓕 P) {V | IsControlIntegrable 𝓕 A V} := by
    have h : (innerSL ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) = mul ℝ ℝ := by
      ext
      rw [innerSL_apply_apply ℝ, ContinuousLinearMap.mul_apply']
      simp
    rw [h]
    exact hI
  filter_upwards [hI₁.ae_itoFormula hS hI₂ hS hX hXc hf] with ω hω t
  simpa only [smul_eq_mul] using hω t

end ContinuousLinearMap.IsControlProcess
