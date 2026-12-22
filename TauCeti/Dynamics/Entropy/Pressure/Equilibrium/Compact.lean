/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Semicontinuity.Basic
public import TauCeti.Dynamics.Entropy.Pressure.Equilibrium.Basic
import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.Dynamics.Ergodic.MeasureEntropy.Pressure.Variational

/-!
# Attainment and compactness of equilibrium states

For continuous maps of compact metric spaces, upper semicontinuity of the entropy map gives
an equilibrium state for each continuous potential and makes the equilibrium states compact.
This holds in the extended reals, so the same argument applies at infinite topological entropy.
-/

public section

open Dynamics MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {X : Type*} [UniformSpace X] [MeasurableSpace X]
  {T : X → X} {φ : X → ℝ} {ν : ProbabilityMeasure X}

/-- Under the variational pressure equality, equilibrium states are precisely the invariant
probability measures that maximize entropy plus mean potential. -/
theorem isEquilibriumState_iff_isMaxOn_of_variational
    (hvar : topologicalPressure T φ = ⨆ η ∈ invariantProbabilities T,
        (measureEntropy (η : Measure X) T : EReal) + (∫ x, φ x ∂(η : Measure X))) :
    IsEquilibriumState T φ ν ↔ ν ∈ invariantProbabilities T ∧
      IsMaxOn (fun η : ProbabilityMeasure X ↦
        (measureEntropy (η : Measure X) T : EReal) + (∫ x, φ x ∂(η : Measure X)))
        (invariantProbabilities T) ν := by
  rw [isEquilibriumState_def, hvar, isMaxOn_iff]
  apply and_congr_right
  intro hν
  constructor
  · intro h η hη
    exact (le_iSup₂_of_le η hη le_rfl).trans_eq h.symm
  · intro h
    exact le_antisymm (le_iSup₂_of_le ν hν le_rfl) (iSup₂_le h)

section Compact

variable [CompactSpace X]

section

variable [OpensMeasurableSpace X]

/-- Adding the mean of a continuous potential preserves upper semicontinuity of entropy on the
invariant-probability space, including at measures of infinite entropy. -/
theorem upperSemicontinuousOn_measureEntropy_add_integral (φ : C(X, ℝ))
    (husc : UpperSemicontinuousOn (fun η : ProbabilityMeasure X ↦
      (measureEntropy (η : Measure X) T : EReal)) (invariantProbabilities T)) :
    UpperSemicontinuousOn (fun η : ProbabilityMeasure X ↦
      (measureEntropy (η : Measure X) T : EReal) + (∫ x, φ x ∂(η : Measure X)))
      (invariantProbabilities T) := by
  have hcont := continuous_coe_real_ereal.comp
    (ProbabilityMeasure.continuous_integral_of_compactSpace φ)
  exact husc.add' (hcont.upperSemicontinuous.upperSemicontinuousOn _) fun _ _ ↦
    EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))

end

variable [BorelSpace X] [T2Space X] [HasOuterApproxClosed X]

/-- If entropy is upper semicontinuous, the set of equilibrium states is compact. -/
private theorem isCompact_setOf_isEquilibriumState_of_variational (hT : Continuous T) (φ : C(X, ℝ))
    (husc : UpperSemicontinuousOn (fun η : ProbabilityMeasure X ↦
      (measureEntropy (η : Measure X) T : EReal)) (invariantProbabilities T))
    (hvar : topologicalPressure T φ = ⨆ η ∈ invariantProbabilities T,
      (measureEntropy (η : Measure X) T : EReal) + (∫ x, φ x ∂(η : Measure X))) :
    IsCompact {η | IsEquilibriumState T φ η} := by
  let F (η : ProbabilityMeasure X) :=
    (measureEntropy (η : Measure X) T : EReal) + (∫ x, φ x ∂(η : Measure X))
  have heq : {η | IsEquilibriumState T φ η} =
      invariantProbabilities T ∩ F ⁻¹' Ici (topologicalPressure T φ) := by
    ext η
    simp only [mem_ofPred_eq, isEquilibriumState_def, mem_inter_iff, mem_preimage, mem_Ici]
    apply and_congr_right
    intro hη
    exact ⟨fun h ↦ h.ge, fun h ↦ le_antisymm (hvar ▸ le_iSup₂_of_le η hη le_rfl) h⟩
  rw [heq]
  exact (upperSemicontinuousOn_measureEntropy_add_integral φ husc).isCompact_inter_preimage_Ici
    (isCompact_invariantProbabilities hT) _

/-- On a nonempty compact space, upper semicontinuity of entropy and the variational pressure
equality give an equilibrium state at every continuous potential. -/
private theorem exists_isEquilibriumState_of_variational [Nonempty X] (hT : Continuous T)
    (φ : C(X, ℝ))
    (husc : UpperSemicontinuousOn (fun η : ProbabilityMeasure X ↦
      (measureEntropy (η : Measure X) T : EReal)) (invariantProbabilities T))
    (hvar : topologicalPressure T φ = ⨆ η ∈ invariantProbabilities T,
      (measureEntropy (η : Measure X) T : EReal) + (∫ x, φ x ∂(η : Measure X))) :
    ∃ η, IsEquilibriumState T φ η := by
  obtain ⟨η, hη, hmax⟩ := (upperSemicontinuousOn_measureEntropy_add_integral φ husc).exists_isMaxOn
    (invariantProbabilities_nonempty hT) (isCompact_invariantProbabilities hT)
  exact ⟨η, (isEquilibriumState_iff_isMaxOn_of_variational hvar).2 ⟨hη, hmax⟩⟩

/-- Under upper semicontinuity, the invariant probabilities of infinite entropy form a
compact set. -/
theorem isCompact_setOf_invariant_measureEntropy_eq_top (hT : Continuous T)
    (husc : UpperSemicontinuousOn (fun η : ProbabilityMeasure X ↦
      (measureEntropy (η : Measure X) T : EReal)) (invariantProbabilities T)) :
    IsCompact {η : ProbabilityMeasure X |
      η ∈ invariantProbabilities T ∧ measureEntropy (η : Measure X) T = ∞} := by
  have heq : {η : ProbabilityMeasure X |
      η ∈ invariantProbabilities T ∧ measureEntropy (η : Measure X) T = ∞} =
      invariantProbabilities T ∩
        (fun η : ProbabilityMeasure X ↦ (measureEntropy (η : Measure X) T : EReal)) ⁻¹'
          Ici (⊤ : EReal) := by
    ext η
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Ici, top_le_iff,
      EReal.coe_ennreal_eq_top_iff]
  rw [heq]
  exact husc.isCompact_inter_preimage_Ici (isCompact_invariantProbabilities hT) _

end Compact

section Metric

variable {Y : Type*} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {S : Y → Y} {ψ : Y → ℝ} {ν' : ProbabilityMeasure Y}

/-- Equilibrium states are precisely the invariant probabilities that maximize free energy. -/
theorem isEquilibriumState_iff_isMaxOn (hS : Continuous S) (hψ : Continuous ψ) :
    IsEquilibriumState S ψ ν' ↔ ν' ∈ invariantProbabilities S ∧
      IsMaxOn (fun η : ProbabilityMeasure Y ↦
        (measureEntropy (η : Measure Y) S : EReal) + (∫ y, ψ y ∂(η : Measure Y)))
        (invariantProbabilities S) ν' :=
  isEquilibriumState_iff_isMaxOn_of_variational
    (topologicalPressure_eq_iSup_measureEntropy_add_integral hS hψ)

/-- If entropy is upper semicontinuous, the set of equilibrium states is compact. -/
theorem isCompact_setOf_isEquilibriumState (hS : Continuous S) (ψ : C(Y, ℝ))
    (husc : UpperSemicontinuousOn (fun η : ProbabilityMeasure Y ↦
      (measureEntropy (η : Measure Y) S : EReal)) (invariantProbabilities S)) :
    IsCompact {η | IsEquilibriumState S ψ η} :=
  isCompact_setOf_isEquilibriumState_of_variational hS ψ husc
    (topologicalPressure_eq_iSup_measureEntropy_add_integral hS ψ.continuous)

/-- On a nonempty compact metric space, upper semicontinuity of entropy gives an equilibrium
state for each continuous potential. -/
theorem exists_isEquilibriumState [Nonempty Y] (hS : Continuous S) (ψ : C(Y, ℝ))
    (husc : UpperSemicontinuousOn (fun η : ProbabilityMeasure Y ↦
      (measureEntropy (η : Measure Y) S : EReal)) (invariantProbabilities S)) :
    ∃ η, IsEquilibriumState S ψ η :=
  exists_isEquilibriumState_of_variational hS ψ husc
    (topologicalPressure_eq_iSup_measureEntropy_add_integral hS ψ.continuous)

/-- If the entropy map is upper semicontinuous and topological entropy is infinite, some
invariant probability has infinite entropy. -/
theorem exists_invariantProbability_measureEntropy_eq_top [Nonempty Y] (hS : Continuous S)
    (husc : UpperSemicontinuousOn (fun η : ProbabilityMeasure Y ↦
      (measureEntropy (η : Measure Y) S : EReal)) (invariantProbabilities S))
    (htop : coverEntropy S univ = ⊤) :
    ∃ η ∈ invariantProbabilities S, measureEntropy (η : Measure Y) S = ∞ := by
  obtain ⟨η, hη⟩ := exists_isEquilibriumState hS (0 : C(Y, ℝ)) husc
  exact ⟨η, (isEquilibriumState_iff_measureEntropy_eq_top _ htop).1 hη⟩

end Metric

end TauCeti
