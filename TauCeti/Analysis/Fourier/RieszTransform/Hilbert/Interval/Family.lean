/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Multiplier.Family
public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Interval.Basic
public import TauCeti.Probability.RandomSums.CoefficientLaw
import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.RandomizedInterval
import TauCeti.Analysis.Normed.Operator.RBounded.Dense
import TauCeti.MeasureTheory.Measure.Haar.Basic
import TauCeti.Probability.RandomSums.CoefficientLaw.Phase

/-!
# Family bounds for interval projections

Let `C` be a bound for the Hilbert transform as a Fourier multiplier on `Lᵖ(ℝ; X)`, where `X` is a
complex Banach space and `1 ≤ p < ∞`. The Fourier projections onto *all* intervals, bounded or
unbounded and with or without endpoints, are then simultaneously bounded by `C` in the randomized
sense. Intervals are described as order-connected subsets of `ℝ`.

* `TauCeti.familyBound_multiplierOperators_indicator_ordConnected_id_le`: for every
  field-symmetric probability law `ν`, the family of all interval projections on `Lᵖ(ℝ; X)` has
  bound at most `C`. For uniform phases this is an `R`-bound, and for standard complex Gaussians a
  `γ`-bound.
* `TauCeti.familyBound_multiplierOperators_indicator_ordConnected_const_le`: let `D` be a
  family of operators `X → Y`. If the Hilbert transform is bounded by `C` on `Lᵖ(ℝ; X)` or on
  `Lᵖ(ℝ; Y)`, then for every field-symmetric probability law the operators whose symbols equal some
  `A ∈ D` on some interval and zero elsewhere have bound at most `C` times that of `D`.

Bounded open intervals and uniform phases are the case of
`TauCeti.FourierMultiplierBound.randomized_intervalProjection_le`. The other intervals follow by
exhaustion, and the other laws by comparison with uniform phases. The second theorem is the case of
intervals of `TauCeti.familyBound_multiplierOperators_indicator_const_le`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §8.3.a, 8.3.1, pp. 192–193.
-/

public noncomputable section

open Filter MeasureTheory MeasureTheory.Measure Set Topology
open scoped ENNReal NNReal

namespace TauCeti

open Probability RBounded

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {C : ℝ≥0}

/-- Projections onto bounded open intervals, tested with uniform phases. -/
private theorem familyBound_phaseLaw_intervalProjection_le
    (h : FourierMultiplierBound p
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C) (hp : p ≠ ∞) :
    familyBound phaseLaw p p
      (multiplierOperators p {m | ∃ a b, m = intervalProjectionSymbol X a b}) ≤ C := by
  refine Dense.familyBound_le_of_forall
    (fourierInvLpDomain.denseRange_toLp (V := ℝ) (X := X) hp) fun k T hT x hx ↦ ?_
  choose m hm hTm using fun i ↦ mem_multiplierOperators.1 (hT i)
  have hm' (i : Fin k) : ∃ a b, m i = intervalProjectionSymbol X a b := hm i
  have hx' (i : Fin k) : ∃ g : fourierInvLpDomain ℝ X p, fourierInvLpDomain.toLp g = x i := hx i
  choose a b hab using hm'
  choose g hg using hx'
  obtain rfl : m = fun i ↦ intervalProjectionSymbol X (a i) (b i) := funext hab
  obtain rfl : (fun i ↦ fourierInvLpDomain.toLp (g i)) = x := funext hg
  let σ := haarMeasure (⊤ : TopologicalSpace.PositiveCompacts Circle)
  rw [(independentPhases_pi σ).lawNorm_Lp_eq_eLpNorm_prod hp fun i ↦ (hTm i).apply_toLp (g i),
    (independentPhases_pi σ).lawNorm_Lp_eq_eLpNorm_prod hp fun i ↦ fourierInvLpDomain.toLp_ae (g i)]
  exact h.randomized_intervalProjection_le Fact.out a b _
    (fun i ↦ fourierInvLpDomain.integrable (g i)) fun i ↦ fourierInvLpDomain.memLp (g i)

variable {ν : Measure ℂ} [IsProbabilityMeasure ν]

/-- **Family bound for interval projections.** Let `1 ≤ p < ∞` and let the Hilbert transform be
bounded by `C` on `Lᵖ(ℝ; X)`. For every field-symmetric probability law, the family of Fourier
projections onto all order-connected subsets of `ℝ` has equal-moment bound at most `C`. -/
theorem familyBound_multiplierOperators_indicator_ordConnected_id_le (hν : SymmetricLaw ℂ id ν)
    (h : FourierMultiplierBound p
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C) (hp : p ≠ ∞) :
    familyBound ν p p (multiplierOperators p
      {m | ∃ I : Set ℝ, I.OrdConnected ∧ m = I.indicator fun _ ↦ ContinuousLinearMap.id ℂ X}) ≤
      C := by
  have hp1 : 1 ≤ p := Fact.out
  refine (familyBound_le_familyBound_of_symmetricLaw hν isUnitLaw_phaseLaw.ae_norm_eq_one _).trans
    ((familyBound_multiplierOperators_le hp ?_).trans
      (familyBound_phaseLaw_intervalProjection_le h hp))
  rintro _ ⟨I, hI, rfl⟩
  -- The symbol is a limit of symbols of bounded open intervals.
  obtain ⟨a, b, hlim⟩ := hI.exists_ae_tendsto_intervalProjectionSymbol X
  refine ⟨fun n ↦ intervalProjectionSymbol X (a n) (b n),
    fun n ↦ (stronglyMeasurable_intervalProjectionSymbol _ _).aestronglyMeasurable, fun n ↦ ?_,
    hlim.mono fun _ hξ x ↦ hξ.eval_const x⟩
  obtain ⟨T, hT⟩ := (h.intervalProjection_of_hilbert hp1 (a n) (b n)).exists_hasFourierSymbol hp
  exact ⟨T, mem_multiplierOperators.2 ⟨_, ⟨a n, b n, rfl⟩, hT⟩, hT⟩

/-- **Constant operators on intervals.** Let `1 ≤ p < ∞`, and let `ν` be a field-symmetric
probability law. Suppose that the Hilbert transform is bounded by `C` on `Lᵖ(ℝ; X)` or on
`Lᵖ(ℝ; Y)`. For a family `D` of operators `X → Y`, the operators whose symbols equal some `A ∈ D` on
some order-connected subset of `ℝ` and zero elsewhere have equal-moment bound at most `C` times that
of `D`. No scalar moment of `ν` is assumed to be finite or nonzero. -/
theorem familyBound_multiplierOperators_indicator_ordConnected_const_le (hν : SymmetricLaw ℂ id ν)
    (hH : FourierMultiplierBound p
        (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C ∨
      FourierMultiplierBound p
        (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ Y) C)
    (hp : p ≠ ∞) (D : Set (X →L[ℂ] Y)) :
    familyBound ν p p (multiplierOperators p
      {m | ∃ I : Set ℝ, I.OrdConnected ∧ ∃ A ∈ D, m = I.indicator fun _ ↦ A}) ≤
      C * familyBound ν p p D := by
  have hp1 : 1 ≤ p := Fact.out
  have := hν.isNegInvariant
  exact familyBound_multiplierOperators_indicator_const_le (𝓘 := {I | I.OrdConnected}) hp
    (hH.imp
      (fun h ↦ ⟨fun _ hI ↦ (h.indicator_ordConnected_id hp1 hI).exists_hasFourierSymbol hp,
        familyBound_multiplierOperators_indicator_ordConnected_id_le hν h hp⟩)
      fun h ↦ ⟨fun _ hI ↦ (h.indicator_ordConnected_id hp1 hI).exists_hasFourierSymbol hp,
        familyBound_multiplierOperators_indicator_ordConnected_id_le hν h hp⟩) D

end TauCeti
