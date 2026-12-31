/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Normed.Module.Completion
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Derivatives of absolutely continuous curves in incomplete normed spaces

The derivative of an absolutely continuous curve in a real normed space `F` that is differentiable
almost everywhere is interval integrable. In a Banach space this is
`AbsolutelyContinuousOnInterval.intervalIntegrable_of_ae_hasDerivAt`, and there even the junk
values of `deriv` at points of nondifferentiability do no harm. Here `F` need not be complete: the
curve is considered in the completion of `F`.

## Main results

* `AbsolutelyContinuousOnInterval.intervalIntegrable_deriv_of_ae_differentiableAt`.
-/

public section

open MeasureTheory Set UniformSpace

/-- The derivative of an absolutely continuous curve in a real normed space, complete or not, is
interval integrable if the curve is differentiable at almost every parameter. -/
theorem AbsolutelyContinuousOnInterval.intervalIntegrable_deriv_of_ae_differentiableAt
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {γ : ℝ → F} {a b : ℝ}
    (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hd : ∀ᵐ t, t ∈ uIoc a b → DifferentiableAt ℝ γ t) :
    IntervalIntegrable (deriv γ) volume a b := by
  let ι : F →ₗᵢ[ℝ] Completion F := Completion.toComplₗᵢ
  have hι : IntervalIntegrable (fun t ↦ ι (deriv γ t)) volume a b := by
    refine (ι.lipschitzWith.comp_absolutelyContinuousOnInterval
      hγ).intervalIntegrable_of_ae_hasDerivAt ?_
    filter_upwards [hd] with t ht hmem
    exact HasFDerivAt.comp_hasDerivAt t ι.toContinuousLinearMap.hasFDerivAt (ht hmem).hasDerivAt
  rw [intervalIntegrable_iff] at hι ⊢
  refine Integrable.mono hι
    (ι.isometry.isEmbedding.aestronglyMeasurable_comp_iff.1 hι.aestronglyMeasurable)
    (.of_forall fun t ↦ (ι.norm_map _).ge)
