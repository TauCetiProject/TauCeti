/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.Poisson.PointProcess

import TauCeti.Probability.PointProcess.Poisson.IntegerValued
import TauCeti.Probability.PointProcess.Poisson.Sampling.Counts
import TauCeti.Probability.PointProcess.Poisson.Superposition.Countable

/-!
# Existence of Poisson point processes

On a Lindelöf space, every locally finite intensity `Λ` is the intensity of a Poisson point
process: there is a probability measure on the point measures `PointMeasure S` under which the
identity is a Poisson point process with intensity `Λ`. Atoms of `Λ` are allowed, so the
realizations may have multiple points. No assumption is made on the σ-algebra. The result covers
every locally finite measure on a Polish space, and every measure finite on compact sets on
a weakly locally compact σ-compact space.

The law is obtained from an explicit sample. An s-finite intensity is a countable sum of finite
ones, and for a finite intensity one draws a Poisson number of independent points. The resulting
random measure is a sum of Dirac measures at every sample point, hence integer-valued. When the
intensity is locally finite, almost every realization is locally finite, so a measurable version
takes values in `PointMeasure S`.

## Main results

* `MeasureTheory.Measure.exists_isPoissonRandomMeasure_sum`: every s-finite measure on a measurable
  space is the intensity of a Poisson random measure whose realizations are countable sums of
  finite integer-valued measures.
* `MeasureTheory.Measure.exists_isPoissonPointProcess`: a locally finite intensity on a Lindelöf
  space has a Poisson law on the point measures.

## References

* G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press, 2018,
  Theorem 3.6, p. 21.
* R. Schneider and W. Weil, *Stochastic and Integral Geometry*, Springer, 2008, Theorem 3.2.1,
  p. 60 (atomless intensities).
-/

public section

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped ENNReal

namespace MeasureTheory.Measure

universe u

/-- A finite measure is the intensity of a Poisson random measure all of whose realizations are
finite and integer-valued: a Poisson number of independent points. -/
private theorem exists_isPoissonRandomMeasure_of_isFiniteMeasure {X : Type u}
    [MeasurableSpace X] (Λ : Measure X) [IsFiniteMeasure Λ] :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (N : Ω → Measure X),
      IsPoissonRandomMeasure P N Λ ∧ ∀ ω, IsFiniteMeasure (N ω) ∧ (N ω).IsIntegerValued := by
  rcases eq_or_ne Λ 0 with rfl | h0
  · exact ⟨PUnit, inferInstance, dirac PUnit.unit, fun _ ↦ 0,
      isPoissonRandomMeasure_zero_iff.2 ⟨measurable_const, ae_of_all _ fun _ ↦ rfl⟩,
      fun _ ↦ ⟨inferInstance, isIntegerValued_zero⟩⟩
  have h0' : Λ Set.univ ≠ 0 := measure_univ_ne_zero.2 h0
  have : IsProbabilityMeasure ((Λ Set.univ)⁻¹ • Λ) :=
    ⟨by simp [ENNReal.inv_mul_cancel h0' (measure_ne_top Λ Set.univ)]⟩
  have hΛ : ((Λ Set.univ).toNNReal : ℝ≥0∞) • (Λ Set.univ)⁻¹ • Λ = Λ := by
    rw [smul_smul, ENNReal.coe_toNNReal (measure_ne_top Λ Set.univ),
      ENNReal.mul_inv_cancel h0' (measure_ne_top Λ Set.univ), one_smul]
  have hS : Measurable fun p : ℕ × (ℕ → X) ↦ ∑ i ∈ Finset.range p.1, dirac (p.2 i) :=
    measurable_from_prod_countable_right fun n ↦ Finset.measurable_sum (Finset.range n)
      fun i _ ↦ measurable_dirac.comp (measurable_pi_apply i)
  have h := isPoissonRandomMeasure_finitePoissonLaw (Λ Set.univ).toNNReal ((Λ Set.univ)⁻¹ • Λ)
  rw [hΛ] at h
  exact ⟨ℕ × (ℕ → X), inferInstance, _, _, h.of_identDistrib hS
    ⟨aemeasurable_id, hS.aemeasurable, by
      rw [map_id, finitePoissonLaw_eq_map_prod_infinitePi]⟩,
    fun p ↦ ⟨inferInstance, Finset.isIntegerValued_sum _ fun i _ ↦ isIntegerValued_dirac (p.2 i)⟩⟩

/-- **Poisson random measures as sums of finite point configurations**: on an arbitrary measurable
space, every s-finite measure `Λ` is the intensity of a Poisson random measure that is, at every
sample point, the sum of a sequence of finite integer-valued measures `ξ n ω`. In particular all of
its realizations are integer-valued. -/
theorem exists_isPoissonRandomMeasure_sum {X : Type u} [MeasurableSpace X] (Λ : Measure X)
    [SFinite Λ] :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (ξ : ℕ → Ω → Measure X),
      (∀ n, Measurable (ξ n)) ∧ (∀ n ω, IsFiniteMeasure (ξ n ω) ∧ (ξ n ω).IsIntegerValued) ∧
        IsPoissonRandomMeasure P (fun ω ↦ Measure.sum fun n ↦ ξ n ω) Λ := by
  choose Ω _ P N hN hint using fun n ↦
    exists_isPoissonRandomMeasure_of_isFiniteMeasure (sfiniteSeq Λ n)
  have (n : ℕ) : IsProbabilityMeasure (P n) := (hN n).isProbabilityMeasure
  -- Superpose independent samples of the finite pieces of the intensity.
  refine ⟨∀ n, Ω n, inferInstance, infinitePi P, fun n ω ↦ N n (ω n),
    fun n ↦ (hN n).measurable.comp (measurable_pi_apply n), fun n ω ↦ hint n (ω n), ?_⟩
  have h := isPoissonRandomMeasure_sum (P := infinitePi P) (N := fun n ω ↦ N n (ω n))
    (Λ := sfiniteSeq Λ) (iIndepFun_infinitePi fun n ↦ (hN n).measurable) fun n ↦
      (hN n).of_identDistrib ((hN n).measurable.comp (measurable_pi_apply n))
        ⟨(hN n).measurable.aemeasurable,
          ((hN n).measurable.comp (measurable_pi_apply n)).aemeasurable, by
          rw [← Function.comp_def (N n), ← map_map (hN n).measurable (measurable_pi_apply n),
            (measurePreserving_eval_infinitePi P n).map_eq]⟩
  rwa [sum_sfiniteSeq] at h

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S]

/-- **Existence of Poisson point processes**: on a Lindelöf space, every locally finite measure `Λ`
is the intensity of a Poisson point process, realized by the identity under a probability measure
on the point measures. -/
theorem exists_isPoissonPointProcess [LindelofSpace S] (Λ : Measure S)
    [IsLocallyFiniteMeasure Λ] :
    ∃ Q : Measure (PointMeasure S), IsProbabilityMeasure Q ∧ IsPoissonPointProcess Q id Λ := by
  have := Λ.finiteSpanningSetsInOpen.sigmaFinite
  obtain ⟨Ω, _, P, ξ, -, hint, hN⟩ := exists_isPoissonRandomMeasure_sum Λ
  obtain ⟨L, hL, hLN⟩ := PointMeasure.exists_measurable_ae_eq hN.measurable.aemeasurable
    (ae_of_all _ fun ω ↦ .sum fun n ↦ (hint n ω).2)
    (hN.ae_isLocallyFiniteMeasure.mono fun _ _ ↦ inferInstance)
  have hLP : IsPoissonPointProcess P L Λ :=
    hN.congr (PointMeasure.measurable_toMeasure.comp hL) (hLN.mono fun _ h ↦ h.symm)
  have hQ : IsPoissonPointProcess (P.map L) id Λ :=
    hLP.of_identDistrib PointMeasure.measurable_toMeasure
      (.comp ⟨hL.aemeasurable, aemeasurable_id, by rw [map_id]⟩ PointMeasure.measurable_toMeasure)
  exact ⟨_, hQ.isProbabilityMeasure, hQ⟩

end MeasureTheory.Measure
