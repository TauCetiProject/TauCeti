/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import TauCeti.Analysis.Bochner.CharFun.Basic
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.WithDensity

/-!
# Characteristic functions of absolutely continuous measures

A measure `P` on a finite-dimensional real inner product space that is absolutely continuous with
respect to Lebesgue measure has a characteristic function that tends to `0` at infinity. For a
finite `P` this is the Riemann-Lebesgue lemma, applied to the Radon-Nikodym density of `P`. For an
infinite `P`, `charFun P` is identically `0` by the convention of the Bochner integral. With
`MeasureTheory.Measure.exists_lt_one_forall_norm_charFun_le_of_tendsto_cocompact`, an absolutely
continuous probability law on `ℝ` then satisfies Cramér's condition.

## Main results

* `MeasureTheory.Measure.AbsolutelyContinuous.tendsto_charFun_cocompact`: the Riemann-Lebesgue
  lemma for absolutely continuous measures.
-/

public section

open Filter
open scoped Topology ENNReal Real

namespace MeasureTheory.Measure

/-- **The Riemann-Lebesgue lemma for absolutely continuous measures.** The characteristic function
of a measure that is absolutely continuous with respect to Lebesgue measure tends to `0` at
infinity. For a finite measure this is the Riemann-Lebesgue lemma, applied to its density.

For an infinite measure the characteristic function is identically `0` by the convention of the
Bochner integral. -/
theorem AbsolutelyContinuous.tendsto_charFun_cocompact {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {P : Measure V} (h : P ≪ volume) :
    Tendsto (charFun P) (cocompact V) (𝓝 0) := by
  by_cases hP : IsFiniteMeasure P
  swap
  · rw [TauCeti.charFun_of_not_isFiniteMeasure hP]
    exact tendsto_const_nhds
  have hc : (-(2 * π)⁻¹ : ℝ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hscale : Tendsto (fun t : V ↦ (-(2 * π)⁻¹ : ℝ) • t) (cocompact V) (cocompact V) :=
    (Homeomorph.smulOfNeZero _ hc).isClosedEmbedding.tendsto_cocompact
  rw [← withDensity_rnDeriv_eq P volume h,
    funext (charFun_withDensity_eq_fourier (measurable_rnDeriv P volume).aemeasurable
      (rnDeriv_lt_top P volume))]
  exact (tendsto_integral_exp_inner_smul_cocompact _).comp hscale

end MeasureTheory.Measure
