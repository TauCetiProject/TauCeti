/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.CompoundPoisson.Basic
public import TauCeti.Probability.LevyProcesses.DiffuseTime
import TauCeti.MeasureTheory.Measure.Decomposition.Atomic
import TauCeti.Probability.ConditionalProbability
import TauCeti.Probability.InfinitelyDivisible.Existence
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
`TauCeti.hasLevyTriplet_gaussianReal_conv_compoundPoissonMeasure`. The remaining cases use
Doeblin's criterion via `TauCeti.IsLevyProcessInLaw.diffuseTime_of_triplet`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal

namespace TauCeti.IsLevyProcessInLaw

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
  {T : LevyTriplet}

/-- With finite jump intensity and no Gaussian part, the marginal at time `t` is a
compound Poisson law of rate `t * ν univ`, translated by the uncompensated drift times `t`.
The same formula gives the point mass at zero when `t = 0`. -/
theorem map_eq_dirac_conv_compoundPoissonMeasure (hX : IsLevyProcessInLaw X P)
    (hT : HasLevyTriplet (P.map (X 1)) T) [IsFiniteMeasure T.levyMeasure]
    (hσ : T.gaussVar = 0) (t : ℝ≥0) :
    P.map (X t) =
      Measure.dirac (t * (T.drift - ∫ x, Real.truncate 1 x ∂T.levyMeasure)) ∗
        compoundPoissonMeasure (t * (T.levyMeasure univ).toNNReal)
          (cond T.levyMeasure univ) := by
  have : IsFiniteMeasure (t • T).levyMeasure := by
    rw [LevyTriplet.smul_levyMeasure]
    infer_instance
  have h := (hX.hasLevyTriplet_map hT t).measure_eq
    (hasLevyTriplet_gaussianReal_conv_compoundPoissonMeasure (t • T))
  simp only [LevyTriplet.smul_gaussVar, hσ, mul_zero, gaussianReal_zero_var,
    LevyTriplet.smul_drift, LevyTriplet.smul_levyMeasure, integral_smul_nnreal_measure,
    NNReal.smul_def, smul_eq_mul, ← mul_sub, Measure.coe_nnreal_smul_apply, ENNReal.toNNReal_mul,
    ENNReal.toNNReal_coe] at h
  rcases eq_or_ne t 0 with rfl | ht
  · simpa using h
  · rw [← Measure.coe_nnreal_smul, cond_smul (ENNReal.coe_ne_zero.2 ht) ENNReal.coe_ne_top] at h
    exact h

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
  have hnull (n : ℕ) : ∀ᵐ t : ℝ≥0 ∂nnvolume, μ.convolutionPower n {-(t * d : ℝ)} = 0 := by
    have hc := (μ.convolutionPower n).countable_positiveSingletons.preimage hinj
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hc.measure_zero nnvolume)] with t ht
    simpa only [mem_preimage, Measure.mem_positiveSingletons_iff, not_not] using ht
  refine diffuseTime_iff_measure_eq_zero.2 ?_
  filter_upwards [ae_all_iff.2 hnull] with t ht
  suffices hm : P.map (X t) {0} = 0 by
    simpa only [Measure.map_apply (hX.measurable t) (measurableSet_singleton 0),
      preimage, mem_singleton_iff] using hm
  rw [hX.map_eq_dirac_conv_compoundPoissonMeasure hT hσ, Measure.dirac_conv,
    Measure.map_apply (by fun_prop) (measurableSet_singleton 0)]
  have heq : (fun y : ℝ ↦ t * d + y) ⁻¹' {0} = {-(t * d : ℝ)} := by
    ext y
    simp
  rw [heq, compoundPoissonMeasure_apply_eq_tsum]
  simp [ht, μ]

/-- A finite-intensity Lévy process with no Gaussian part and zero uncompensated drift fails
`DiffuseTime`. -/
private theorem not_diffuseTime_of_linearDrift_eq_zero (hX : IsLevyProcessInLaw X P)
    (hT : HasLevyTriplet (P.map (X 1)) T) [IsFiniteMeasure T.levyMeasure]
    (hσ : T.gaussVar = 0) (hd : T.drift - ∫ x, Real.truncate 1 x ∂T.levyMeasure = 0) :
    ¬ DiffuseTime X P := by
  intro h
  have : NeBot (ae nnvolume) := ae_neBot.2 (by simp [← Measure.measure_univ_ne_zero])
  obtain ⟨t, ht⟩ := (diffuseTime_iff_measure_eq_zero.1 h).exists
  have hm : P.map (X t) {0} = 0 := by
    simpa only [Measure.map_apply (hX.measurable t) (measurableSet_singleton 0),
      preimage, mem_singleton_iff] using ht
  rw [hX.map_eq_dirac_conv_compoundPoissonMeasure hT hσ, hd, mul_zero, Measure.dirac_zero_conv,
    compoundPoissonMeasure_apply_eq_tsum] at hm
  -- The term at jump count zero is strictly positive even when the intensity is zero.
  exact (not_le_of_gt (Real.exp_pos _)) (by simpa using tsum_eq_zero_iff.1 hm 0)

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
