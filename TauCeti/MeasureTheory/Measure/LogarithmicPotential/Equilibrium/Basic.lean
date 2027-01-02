/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.LogarithmicPotential.Potential
import Mathlib.MeasureTheory.Measure.Prokhorov
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Dirac

/-!
# Existence of equilibrium measures

On a second-countable metric space, Prokhorov's theorem shows that the probability measures carried
by a compact set `K` form a compact set in the weak topology. Combining this with lower
semicontinuity of the logarithmic energy
(`MeasureTheory.ProbabilityMeasure.lowerSemicontinuousOn_logarithmicEnergy`) yields the existence
of an **equilibrium measure** (`MeasureTheory.ProbabilityMeasure.IsEquilibriumMeasure K μ`) — a
probability measure carried by `K` that minimizes `logarithmicEnergy`, so that
`exp (-I(μ)) = TauCeti.logarithmicCapacity K` — for every nonempty compact set `K`.

## Main definitions

* `MeasureTheory.ProbabilityMeasure.IsEquilibriumMeasure K μ`: predicate that `μ` is carried by `K`
  and minimizes `logarithmicEnergy` among probability measures carried by `K`.

## Main statements

* `MeasureTheory.ProbabilityMeasure.isEquilibriumMeasure_iff`: characterizing equivalence.
* `MeasureTheory.ProbabilityMeasure.isEquilibriumMeasure_singleton_iff`: the equilibrium measure of
  a point is the point mass.
* `MeasureTheory.ProbabilityMeasure.exists_isEquilibriumMeasure`: every nonempty compact set carries
  an equilibrium measure.
* `IsEquilibriumMeasure.exp_neg_logarithmicEnergy_eq_logarithmicCapacity` (in namespace
  `MeasureTheory.ProbabilityMeasure`): any equilibrium measure of a compact set `K` satisfies
  `exp (-I(μ)) = logarithmicCapacity K`.
* `IsEquilibriumMeasure.logarithmicEnergy_eq_neg_log_logarithmicCapacity` (in namespace
  `MeasureTheory.ProbabilityMeasure`): the same statement for the energy,
  `I(μ) = -log (logarithmicCapacity K)`.
* `IsCompact.exists_exp_neg_logarithmicEnergy_eq_logarithmicCapacity`: every nonempty compact set
  carries a probability measure attaining `TauCeti.logarithmicCapacity K`.

## References

* S. V. Borodachov, D. P. Hardin and E. B. Saff, *Discrete Energy on Rectifiable Sets*, §4.1,
  Lemma 4.1.3.
* J. B. Conway, *Functions of One Complex Variable II*, Chapter 21, Theorem 7.9.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology

namespace MeasureTheory.ProbabilityMeasure

section Equilibrium

variable {α : Type*} [PseudoEMetricSpace α] [MeasurableSpace α]

/-- A probability measure `μ` is an **equilibrium measure** for a set `K` if it is carried by `K`
and minimizes `logarithmicEnergy` among all probability measures carried by `K`. -/
def IsEquilibriumMeasure (K : Set α) (μ : ProbabilityMeasure α) : Prop :=
  (μ : Measure α) Kᶜ = 0 ∧
    IsMinOn (fun ν : ProbabilityMeasure α ↦ ν.logarithmicEnergy)
      {ν : ProbabilityMeasure α | (ν : Measure α) Kᶜ = 0} μ

/-- Characterization of `IsEquilibriumMeasure`. -/
theorem isEquilibriumMeasure_iff {K : Set α} {μ : ProbabilityMeasure α} :
    IsEquilibriumMeasure K μ ↔
      (μ : Measure α) Kᶜ = 0 ∧
        ∀ ν : ProbabilityMeasure α, (ν : Measure α) Kᶜ = 0 →
          μ.logarithmicEnergy ≤ ν.logarithmicEnergy := by
  simp only [IsEquilibriumMeasure, isMinOn_iff, Set.mem_ofPred_eq]

/-- The equilibrium measure of a one-point set is the point mass, the only probability measure
carried by it. -/
@[simp]
theorem isEquilibriumMeasure_singleton_iff [MeasurableSingletonClass α] {x : α}
    {μ : ProbabilityMeasure α} :
    IsEquilibriumMeasure {x} μ ↔ (μ : Measure α) = Measure.dirac x := by
  have hdirac (ν : ProbabilityMeasure α) (hν : (ν : Measure α) {x}ᶜ = 0) :
      (ν : Measure α) = Measure.dirac x :=
    Measure.eq_dirac_of_measure_singleton_eq_one
      ((prob_compl_eq_zero_iff (measurableSet_singleton x)).1 hν)
  refine ⟨fun h => hdirac μ (isEquilibriumMeasure_iff.1 h).1, fun h =>
    isEquilibriumMeasure_iff.2 ⟨by simp [h], fun ν hν => ?_⟩⟩
  rw [toMeasure_injective (h.trans (hdirac ν hν).symm)]

/-- An equilibrium measure of a compact set `K` satisfies `exp (-I(μ)) = logarithmicCapacity K`. -/
theorem IsEquilibriumMeasure.exp_neg_logarithmicEnergy_eq_logarithmicCapacity {K : Set α}
    {μ : ProbabilityMeasure α} (hK : IsCompact K) (hμ : IsEquilibriumMeasure K μ) :
    EReal.exp (-μ.logarithmicEnergy) = TauCeti.logarithmicCapacity K := by
  refine le_antisymm ?_ ?_
  · exact TauCeti.exp_neg_logarithmicEnergy_le_logarithmicCapacity subset_rfl hK hμ.1
  · rw [TauCeti.logarithmicCapacity_le_iff]
    intro ν L hLK _ hνL
    have hνK : (ν : Measure α) Kᶜ = 0 :=
      measure_mono_null (compl_subset_compl.mpr hLK) hνL
    exact EReal.exp_monotone (EReal.neg_le_neg_iff.mpr ((isEquilibriumMeasure_iff.mp hμ).2 ν hνK))

/-- The energy of an equilibrium measure of a compact set `K` is `-log (logarithmicCapacity K)`,
which is `⊤` when the capacity is zero. -/
theorem IsEquilibriumMeasure.logarithmicEnergy_eq_neg_log_logarithmicCapacity {K : Set α}
    {μ : ProbabilityMeasure α} (hK : IsCompact K) (hμ : IsEquilibriumMeasure K μ) :
    μ.logarithmicEnergy = -ENNReal.log (TauCeti.logarithmicCapacity K) := by
  rw [← hμ.exp_neg_logarithmicEnergy_eq_logarithmicCapacity hK, EReal.log_exp, neg_neg]

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]

/-- **Existence of an equilibrium measure**: every nonempty compact set `K` carries an equilibrium
measure minimizing `MeasureTheory.ProbabilityMeasure.logarithmicEnergy`. -/
theorem exists_isEquilibriumMeasure {K : Set X} (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ μ : ProbabilityMeasure X, IsEquilibriumMeasure K μ := by
  let S : Set (ProbabilityMeasure X) := {ν : ProbabilityMeasure X | (ν : Measure X) Kᶜ = 0}
  have hS_ne : S.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hne
    refine ⟨diracProba x₀, ?_⟩
    dsimp only [S, mem_ofPred_eq]
    rw [diracProba_toMeasure_apply' x₀ hK.measurableSet.compl]
    simp [hx₀]
  have hS_compact : IsCompact S := by
    have hcomp := isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le
      (E := X) (u := fun _ : ℕ ↦ 0) (K := fun _ : ℕ ↦ K) tendsto_const_nhds
      (fun _ ↦ hK) (Or.inr monotone_const)
    convert hcomp using 1
    ext μ
    simp only [S, mem_ofPred_eq, nonpos_iff_eq_zero, forall_const]
    rw [← ENNReal.coe_eq_zero, ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  exact (lowerSemicontinuousOn_logarithmicEnergy hK.isBounded).exists_isMinOn hS_ne hS_compact

end Equilibrium

end MeasureTheory.ProbabilityMeasure

namespace TauCeti

open MeasureTheory Set

/-- Every nonempty compact set `K` in a second-countable metric space carries a probability measure
`μ` with `exp (-I(μ)) = TauCeti.logarithmicCapacity K`, i.e. an equilibrium measure attaining the
capacity. -/
theorem _root_.IsCompact.exists_exp_neg_logarithmicEnergy_eq_logarithmicCapacity
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    {K : Set X} (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ μ : ProbabilityMeasure X, (μ : Measure X) Kᶜ = 0 ∧
      EReal.exp (-μ.logarithmicEnergy) = logarithmicCapacity K := by
  obtain ⟨μ, hμ⟩ := ProbabilityMeasure.exists_isEquilibriumMeasure hK hne
  exact ⟨μ, hμ.1, hμ.exp_neg_logarithmicEnergy_eq_logarithmicCapacity hK⟩

end TauCeti
