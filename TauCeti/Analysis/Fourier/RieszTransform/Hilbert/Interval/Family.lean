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
import TauCeti.Analysis.Normed.Module.SteinhausSum.Lp
import TauCeti.Analysis.Normed.Operator.RBounded.Algebra
import TauCeti.Analysis.Normed.Operator.RBounded.Dense
import TauCeti.Analysis.Normed.Operator.RBounded.Pointwise
import TauCeti.MeasureTheory.Measure.Haar.Basic
import TauCeti.Topology.Order.Interval.Exhaustion

/-!
# Family bounds for interval projections

Let `C` be a bound for the Hilbert transform as a Fourier multiplier on `Lᵖ(ℝ; X)`, where `X` is a
complex Banach space and `1 ≤ p < ∞`. The Fourier projections onto *all* intervals, bounded or
unbounded and with or without endpoints, are then simultaneously bounded by `C` in the randomized
sense. Intervals are described as order-connected subsets of `ℝ`.

* `TauCeti.FourierMultiplierBound.indicator_ordConnected_const`: if the Hilbert transform is bounded
  by `C` on `Lᵖ(ℝ; X)` or on `Lᵖ(ℝ; Y)`, then the symbol equal to an operator `A : X → Y` on an
  interval and to zero elsewhere has Fourier multiplier bound `‖A‖ C`. This includes `p = ∞`.
* `TauCeti.familyBound_multiplierOperators_indicator_id_le`: for every field-symmetric probability
  law `ν`, the family of all interval projections on `Lᵖ(ℝ; X)` has bound at most `C`. For uniform
  phases this is an `R`-bound, and for standard complex Gaussians a `γ`-bound.
* `TauCeti.familyBound_multiplierOperators_indicator_const_le`: let `D` be a family of operators
  `X → Y` and let `ν` moreover have finite nonzero scalar moment of order `p`. If the Hilbert
  transform is bounded by `C` on `Lᵖ(ℝ; X)` or on `Lᵖ(ℝ; Y)`, then the operators whose symbols equal
  some `A ∈ D` on some interval and zero elsewhere have bound at most `C` times that of `D`.

Bounded open intervals and uniform phases are the case of
`TauCeti.FourierMultiplierBound.randomized_intervalProjection_le`. The other intervals follow by
exhaustion, and the other laws by comparison with uniform phases.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §8.3.a, 8.3.1, pp. 192–193.
-/

public noncomputable section

open Filter MeasureTheory MeasureTheory.Measure Set Topology
open scoped ENNReal NNReal FourierTransform

namespace TauCeti

open Probability RBounded

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y] {p : ℝ≥0∞} {C : ℝ≥0} {I : Set ℝ}

omit [CompleteSpace X] in
/-- The interval projection symbol agrees almost everywhere with the indicator of the compact
interval with the same endpoints. -/
private theorem intervalProjectionSymbol_ae_eq_indicator_Icc (a b : ℝ) :
    intervalProjectionSymbol X a b =ᵐ[volume]
      (Icc a b).indicator fun _ ↦ ContinuousLinearMap.id ℂ X := by
  rw [intervalProjectionSymbol_def]
  exact indicator_ae_eq_of_ae_eq_set Ioo_ae_eq_Icc

/-- A Hilbert multiplier bound controls the projection onto every order-connected subset of `ℝ`
with the same constant. -/
theorem FourierMultiplierBound.indicator_ordConnected_id
    (h : FourierMultiplierBound p
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C)
    (hp : 1 ≤ p) (hI : I.OrdConnected) :
    FourierMultiplierBound p (I.indicator fun _ ↦ ContinuousLinearMap.id ℂ X) C := by
  obtain ⟨a, b, hmono, rfl⟩ := hI.exists_monotone_iUnion_Icc_eq
  refine .of_ae_tendsto (zero_lt_one.trans_le hp).ne'
    (M := fun n ↦ (Icc (a n) (b n)).indicator fun _ ↦ ContinuousLinearMap.id ℂ X)
    (fun n ↦ (stronglyMeasurable_const.indicator measurableSet_Icc).aestronglyMeasurable)
    (fun n ↦ (h.intervalProjection_of_hilbert hp (a n) (b n)).congr
      (intervalProjectionSymbol_ae_eq_indicator_Icc _ _)) (.of_forall fun ξ x ↦ ?_)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hmono.indicator_eventuallyEq_iUnion _
    (fun _ ↦ ContinuousLinearMap.id ℂ X) ξ] with n hn
  rw [hn]

/-- If the Hilbert transform is bounded by `C` on the input or on the output space, then the symbol
equal to a fixed operator `A` on an order-connected subset of `ℝ` and to zero elsewhere has Fourier
multiplier bound `‖A‖ C`. -/
theorem FourierMultiplierBound.indicator_ordConnected_const
    (hH : FourierMultiplierBound p
        (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C ∨
      FourierMultiplierBound p
        (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ Y) C)
    (hp : 1 ≤ p) (hI : I.OrdConnected) (A : X →L[ℂ] Y) :
    FourierMultiplierBound p (I.indicator fun _ ↦ A) (‖A‖₊ * C) := by
  rcases hH with hX | hY
  · exact (hX.indicator_ordConnected_id hp hI).indicator_const A
  · exact (hY.indicator_ordConnected_id hp hI).indicator_const_of_codomain A

variable [Fact (1 ≤ p)]

omit [CompleteSpace X] in
/-- For uniform phases, the random norm of elements of `Lᵖ(ℝ; X)` is the joint seminorm of the
randomized sum of representatives. -/
private theorem lawNorm_phaseLaw_eq_eLpNorm_prod {σ : Measure Circle} [IsProbabilityMeasure σ]
    [σ.IsMulLeftInvariant] (hp : p ≠ ∞) {k : ℕ} {F : Fin k → Lp X p (volume : Measure ℝ)}
    {f : Fin k → ℝ → X} (h : ∀ i, (F i : ℝ → X) =ᵐ[volume] f i) :
    lawNorm phaseLaw p F = eLpNorm (fun z : ℝ × (Fin k → Circle) ↦ ∑ i, (z.2 i : ℂ) • f i z.1) p
      (volume.prod (Measure.pi fun _ ↦ σ)) := by
  have key := eLpNorm_sum_circle_smul_prod_eq_eLpNorm_steinhausMoment (ν := σ)
    (Equiv.refl (Fin k)) (fun i ↦ (Lp.aestronglyMeasurable (F i)).congr (h i)) p.toReal
  rw [ENNReal.ofReal_toReal hp] at key
  rw [key, lawNorm_Lp_eq_eLpNorm_lawNorm hp,
    ← eLpNorm_ofReal _ (.of_forall fun _ ↦ steinhausMoment_nonneg _)]
  refine eLpNorm_congr_ae ?_
  filter_upwards [ae_all_iff.2 h] with t ht
  have hphase := lawNorm_phaseLaw p.toReal fun i ↦ f i t
  rw [ENNReal.ofReal_toReal hp] at hphase
  simpa only [ht, Equiv.refl_symm, Equiv.refl_apply, Function.comp_apply] using hphase

/-- Projections onto bounded open intervals, tested with uniform phases. -/
private theorem familyBound_phaseLaw_intervalProjection_le
    (h : FourierMultiplierBound p
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C) (hp : p ≠ ∞) :
    familyBound phaseLaw p p
      (multiplierOperators p {m | ∃ a b, m = intervalProjectionSymbol X a b}) ≤ C := by
  refine familyBound_le_of_dense (isUnitLaw_phaseLaw.memLp_id p) Fact.out
    (fourierInvLpDomain.denseRange_toLp (V := ℝ) (X := X) hp) fun k T hT x hx ↦ ?_
  choose m hm hTm using fun i ↦ mem_multiplierOperators.1 (hT i)
  have hm' (i : Fin k) : ∃ a b, m i = intervalProjectionSymbol X a b := hm i
  have hx' (i : Fin k) : ∃ g : fourierInvLpDomain ℝ X p, fourierInvLpDomain.toLp g = x i := hx i
  choose a b hab using hm'
  choose g hg using hx'
  obtain rfl : m = fun i ↦ intervalProjectionSymbol X (a i) (b i) := funext hab
  obtain rfl : (fun i ↦ fourierInvLpDomain.toLp (g i)) = x := funext hg
  let σ := haarMeasure (⊤ : TopologicalSpace.PositiveCompacts Circle)
  rw [lawNorm_phaseLaw_eq_eLpNorm_prod (σ := σ) hp fun i ↦ (hTm i).apply_toLp (g i),
    lawNorm_phaseLaw_eq_eLpNorm_prod (σ := σ) hp fun i ↦ fourierInvLpDomain.toLp_ae (g i)]
  exact h.randomized_intervalProjection_le Fact.out a b _
    (fun i ↦ fourierInvLpDomain.integrable (g i)) fun i ↦ fourierInvLpDomain.memLp (g i)

variable {ν : Measure ℂ} [IsProbabilityMeasure ν]

/-- **Family bound for interval projections.** Let `1 ≤ p < ∞` and let the Hilbert transform be
bounded by `C` on `Lᵖ(ℝ; X)`. For every field-symmetric probability law, the family of Fourier
projections onto all order-connected subsets of `ℝ` has equal-moment bound at most `C`. -/
theorem familyBound_multiplierOperators_indicator_id_le (hν : SymmetricLaw ℂ id ν)
    (h : FourierMultiplierBound p
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C) (hp : p ≠ ∞) :
    familyBound ν p p (multiplierOperators p
      {m | ∃ I : Set ℝ, I.OrdConnected ∧ m = I.indicator fun _ ↦ ContinuousLinearMap.id ℂ X}) ≤
      C := by
  have hp1 : 1 ≤ p := Fact.out
  refine (familyBound_le_familyBound_of_symmetricLaw hν isUnitLaw_phaseLaw.ae_norm_eq_one _).trans
    ((familyBound_multiplierOperators_le hp (isUnitLaw_phaseLaw.memLp_id p) ?_ ?_).trans
      (familyBound_phaseLaw_intervalProjection_le h hp))
  · rw [isUnitLaw_phaseLaw.eLpNorm_id (zero_lt_one.trans_le hp1).ne']
    exact one_ne_zero
  rintro _ ⟨I, hI, rfl⟩
  -- Exhaust the interval by compact intervals.
  obtain ⟨a, b, hmono, rfl⟩ := hI.exists_monotone_iUnion_Icc_eq
  refine isSymbolLimit_iff.2 ⟨fun n ↦ intervalProjectionSymbol X (a n) (b n),
    fun n ↦ (stronglyMeasurable_intervalProjectionSymbol _ _).aestronglyMeasurable, fun n ↦ ?_, ?_⟩
  · obtain ⟨T, hT⟩ := (h.intervalProjection_of_hilbert hp1 (a n) (b n)).exists_hasFourierSymbol hp
    exact ⟨T, mem_multiplierOperators.2 ⟨_, ⟨a n, b n, rfl⟩, hT⟩, hT⟩
  · filter_upwards [ae_all_iff.2 fun n ↦
      intervalProjectionSymbol_ae_eq_indicator_Icc (X := X) (a n) (b n)] with ξ hξ x
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hmono.indicator_eventuallyEq_iUnion _
      (fun _ ↦ ContinuousLinearMap.id ℂ X) ξ] with n hn
    rw [hξ n, hn]

/-- **Constant operators on intervals.** Let `1 ≤ p < ∞`, and let `ν` be a field-symmetric
probability law with finite nonzero scalar moment of order `p`. Suppose that the Hilbert transform
is bounded by `C` on `Lᵖ(ℝ; X)` or on `Lᵖ(ℝ; Y)`. For a family `D` of operators `X → Y`, the
operators whose symbols equal some `A ∈ D` on some order-connected subset of `ℝ` and zero elsewhere
have equal-moment bound at most `C` times that of `D`. -/
theorem familyBound_multiplierOperators_indicator_const_le (hν : SymmetricLaw ℂ id ν)
    (hνp : MemLp id p ν) (h0 : eLpNorm id p ν ≠ 0)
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
  -- The operators in `D` act pointwise on `Lᵖ` with the same bound.
  have hE : familyBound ν p p ((fun A : X →L[ℂ] Y ↦ A.compLpL p (volume : Measure ℝ)) '' D) ≤
      familyBound ν p p D := by
    refine familyBound_Lp_le_of_ae_eq_apply hp ?_
    rintro _ ⟨A, hA, rfl⟩
    exact ⟨fun _ ↦ A, .of_forall fun _ ↦ hA, fun f ↦ A.coeFn_compLpL f⟩
  -- Compose with the interval projections on the side where the Hilbert transform is bounded.
  rcases hH with hX | hY
  · refine (familyBound_mono ?_).trans ((familyBound_comp_le hνp h0 _ _).trans
      ((mul_le_mul' hE (familyBound_multiplierOperators_indicator_id_le hν hX hp)).trans_eq
        (mul_comm _ _)))
    intro T hT
    obtain ⟨_, ⟨I, hI, A, hA, rfl⟩, hT⟩ := mem_multiplierOperators.1 hT
    obtain ⟨P, hP⟩ := (hX.indicator_ordConnected_id hp1 hI).exists_hasFourierSymbol hp
    refine ⟨_, ⟨A, hA, rfl⟩, P, mem_multiplierOperators.2 ⟨_, ⟨I, hI, rfl⟩, hP⟩, ?_⟩
    refine ((A.hasFourierSymbol_compLpL.comp hP).congr (.of_forall fun ξ ↦ ?_)).unique hT hp
    by_cases hξ : ξ ∈ I <;> simp [hξ]
  · refine (familyBound_mono ?_).trans ((familyBound_comp_le hνp h0 _ _).trans
      (mul_le_mul' (familyBound_multiplierOperators_indicator_id_le hν hY hp) hE))
    intro T hT
    obtain ⟨_, ⟨I, hI, A, hA, rfl⟩, hT⟩ := mem_multiplierOperators.1 hT
    obtain ⟨P, hP⟩ := (hY.indicator_ordConnected_id hp1 hI).exists_hasFourierSymbol hp
    refine ⟨P, mem_multiplierOperators.2 ⟨_, ⟨I, hI, rfl⟩, hP⟩, _, ⟨A, hA, rfl⟩, ?_⟩
    refine ((hP.comp A.hasFourierSymbol_compLpL).congr (.of_forall fun ξ ↦ ?_)).unique hT hp
    by_cases hξ : ξ ∈ I <;> simp [hξ]

end TauCeti
