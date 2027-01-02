/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LevyProcesses.DiffuseTime.Basic
import TauCeti.MeasureTheory.Measure.Decomposition.Atomic
import TauCeti.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import TauCeti.Probability.LevyProcesses.Jump.Summable
import TauCeti.Probability.LevyProcesses.Triplet

/-!
# The triplet criterion for spending no time at zero

A real Lévy process spends no time at zero unless it has zero Gaussian variance, finite
jump intensity, and zero linear drift after removing compensation. In the finite-intensity,
zero-variance case the marginal is a translate of a compound Poisson law. Its possible
atoms before translation lie in a fixed countable union of atom sets of convolution powers.
A nonzero linear drift visits that union at only countably many times. With zero linear
drift, the probability of no jumps gives a positive mass at zero.

The criterion identifies when the no-ties hypothesis for the time of the supremum applies.
The finite-intensity calculation uses
`TauCeti.IsLevyProcessInLaw.map_eq_gaussianReal_conv_compoundPoissonMeasure`.
The remaining cases use Doeblin's criterion via `TauCeti.IsLevyProcessInLaw.diffuseTime_of_triplet`.
The zero-drift bound is `TauCeti.IsLevyProcessInLaw.expNeg_le_measure_eq_zero`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal

namespace TauCeti.IsLevyProcessInLaw

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
  {T : LevyTriplet}

/-- With finite jump intensity, a nonzero uncompensated drift makes the zero atoms of the
marginals occur only at a Lebesgue-null set of times. -/
private theorem diffuseTime_of_linearDrift_ne_zero (hX : IsLevyProcessInLaw X P)
    (hT : HasLevyTriplet (P.map (X 1)) T) [IsFiniteMeasure T.levyMeasure]
    (hσ : T.gaussVar = 0) (hd : T.drift - ∫ x, Real.truncate 1 x ∂T.levyMeasure ≠ 0) :
    DiffuseTime X P := by
  let d := T.drift - ∫ x, Real.truncate 1 x ∂T.levyMeasure
  let μ := cond T.levyMeasure univ
  have hinj : Function.Injective (fun t : ℝ≥0 ↦ -(t * d : ℝ)) :=
    fun s t h ↦ NNReal.coe_injective (mul_right_cancel₀ hd (neg_injective h))
  have hmeas : Measurable (fun t : ℝ≥0 ↦ -(t * d : ℝ)) := by fun_prop
  have := Measure.nullSingletonClass_map_of_injective (μ := nnvolume) hmeas.aemeasurable hinj
  have hnull (n : ℕ) : ∀ᵐ t : ℝ≥0 ∂nnvolume, μ.convolutionPower n {-(t * d : ℝ)} = 0 :=
    ae_of_ae_map hmeas.aemeasurable (Measure.ae_measure_singleton_eq_zero (μ.convolutionPower n))
  refine diffuseTime_iff_measure_eq_zero.2 ?_
  filter_upwards [ae_all_iff.2 hnull] with t ht
  suffices hm : P.map (X t) {0} = 0 by
    simpa only [Measure.map_apply (hX.measurable t) (measurableSet_singleton 0),
      preimage, mem_singleton_iff] using hm
  rw [hX.map_eq_gaussianReal_conv_compoundPoissonMeasure hT, hσ, mul_zero, gaussianReal_zero_var,
    Measure.dirac_conv, Measure.map_apply (by fun_prop) (measurableSet_singleton 0)]
  rw [Set.preimage_add_left_singleton, add_zero, compoundPoissonMeasure_apply_eq_tsum]
  simp only [d, μ] at ht
  simp [ht]

/-- A finite-intensity Lévy process with no Gaussian part and zero uncompensated drift fails
`DiffuseTime`. -/
private theorem not_diffuseTime_of_linearDrift_eq_zero (hX : IsLevyProcessInLaw X P)
    (hT : HasLevyTriplet (P.map (X 1)) T) [IsFiniteMeasure T.levyMeasure]
    (hσ : T.gaussVar = 0) (hd : T.drift - ∫ x, Real.truncate 1 x ∂T.levyMeasure = 0) :
    ¬ DiffuseTime X P := by
  intro h
  have : NeBot (ae nnvolume) := ae_neBot.2 (by simp [← Measure.measure_univ_ne_zero])
  obtain ⟨t, ht⟩ := (diffuseTime_iff_measure_eq_zero.1 h).exists
  have hle := hX.expNeg_le_measure_eq_zero hT hσ (sub_eq_zero.1 hd) t
  have hzero := ENNReal.coe_eq_zero.1 (nonpos_iff_eq_zero.1 (hle.trans ht.le))
  exact ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)
    (ENNReal.expNeg_eq_zero_iff.1 hzero)

/-- The probability of being at zero is positive on a set of times of positive Lebesgue measure
exactly when the triplet has zero Gaussian variance, finite jump intensity, and zero drift after
removing compensation. -/
theorem not_diffuseTime_iff (hX : IsLevyProcessInLaw X P) (hT : HasLevyTriplet (P.map (X 1)) T) :
    ¬ DiffuseTime X P ↔ T.gaussVar = 0 ∧ IsFiniteMeasure T.levyMeasure ∧
      T.drift = ∫ x, Real.truncate 1 x ∂T.levyMeasure := by
  refine ⟨fun h ↦ ?_, fun ⟨hσ, hν, hd⟩ ↦
    hX.not_diffuseTime_of_linearDrift_eq_zero hT hσ (sub_eq_zero.2 hd)⟩
  have hσ : T.gaussVar = 0 := by
    by_contra hne
    exact h (hX.diffuseTime_of_triplet hT (.inl (pos_of_ne_zero hne)))
  have hν : IsFiniteMeasure T.levyMeasure :=
    ⟨lt_top_iff_ne_top.2 fun heq ↦ h (hX.diffuseTime_of_triplet hT (.inr heq))⟩
  exact ⟨hσ, hν, sub_eq_zero.1 <| not_not.1 fun hd ↦
    h (hX.diffuseTime_of_linearDrift_ne_zero hT hσ hd)⟩

end TauCeti.IsLevyProcessInLaw
