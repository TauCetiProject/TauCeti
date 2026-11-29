/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Semicontinuity.Basic
public import TauCeti.Dynamics.Entropy.Pressure.Equilibrium
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Attainment and compactness of equilibrium states

Under the variational pressure equality, upper semicontinuity of the entropy map gives an
equilibrium state for each continuous potential and makes the set of equilibrium states compact.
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
theorem isEquilibriumState_iff_isMaxOn
    (hvar : topologicalPressure T φ = ⨆ η ∈ invariantProbabilities T,
        (measureEntropy (η : Measure X) T : EReal) + (∫ x, φ x ∂(η : Measure X))) :
    IsEquilibriumState T φ ν ↔ ν ∈ invariantProbabilities T ∧
      IsMaxOn (fun η : ProbabilityMeasure X ↦
        (measureEntropy (η : Measure X) T : EReal) + (∫ x, φ x ∂(η : Measure X)))
        (invariantProbabilities T) ν := by
  rw [IsEquilibriumState, hvar, isMaxOn_iff]
  apply and_congr_right
  intro hν
  constructor
  · intro h η hη
    exact (le_iSup₂_of_le η hη le_rfl).trans_eq h.symm
  · intro h
    exact le_antisymm (le_iSup₂_of_le ν hν le_rfl) (iSup₂_le h)

section Compact

variable [CompactSpace X] [BorelSpace X]

/-- Adding the mean of a continuous potential preserves upper semicontinuity of entropy on the
invariant-probability space, including at measures of infinite entropy. -/
theorem upperSemicontinuousOn_measureEntropy_add_integral (φ : C(X, ℝ))
    (husc : UpperSemicontinuousOn (fun η : ProbabilityMeasure X ↦
      (measureEntropy (η : Measure X) T : EReal)) (invariantProbabilities T)) :
    UpperSemicontinuousOn (fun η : ProbabilityMeasure X ↦
      (measureEntropy (η : Measure X) T : EReal) + (∫ x, φ x ∂(η : Measure X)))
      (invariantProbabilities T) := by
  have hcont := continuous_coe_real_ereal.comp
    (ProbabilityMeasure.continuous_integral_continuousMap φ)
  exact husc.add' (hcont.upperSemicontinuous.upperSemicontinuousOn _) fun _ _ ↦
    EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))

variable [T2Space X] [HasOuterApproxClosed X]

/-- If entropy is upper semicontinuous, the set of equilibrium states is compact. -/
theorem isCompact_setOf_isEquilibriumState (hT : Continuous T) (φ : C(X, ℝ))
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
    simp only [mem_ofPred_eq, IsEquilibriumState, mem_inter_iff, mem_preimage, mem_Ici]
    apply and_congr_right
    intro hη
    exact ⟨fun h ↦ h.ge, fun h ↦ le_antisymm (hvar ▸ le_iSup₂_of_le η hη le_rfl) h⟩
  rw [heq]
  exact (upperSemicontinuousOn_measureEntropy_add_integral φ husc).isCompact_inter_preimage_Ici
    (isCompact_invariantProbabilities hT) _

/-- On a nonempty compact space, upper semicontinuity of entropy and the variational pressure
equality give an equilibrium state at every continuous potential. -/
theorem exists_isEquilibriumState [Nonempty X] (hT : Continuous T) (φ : C(X, ℝ))
    (husc : UpperSemicontinuousOn (fun η : ProbabilityMeasure X ↦
      (measureEntropy (η : Measure X) T : EReal)) (invariantProbabilities T))
    (hvar : topologicalPressure T φ = ⨆ η ∈ invariantProbabilities T,
      (measureEntropy (η : Measure X) T : EReal) + (∫ x, φ x ∂(η : Measure X))) :
    ∃ η, IsEquilibriumState T φ η := by
  obtain ⟨η, hη, hmax⟩ := (upperSemicontinuousOn_measureEntropy_add_integral φ husc).exists_isMaxOn
    (invariantProbabilities_nonempty hT) (isCompact_invariantProbabilities hT)
  exact ⟨η, (isEquilibriumState_iff_isMaxOn hvar).2 ⟨hη, hmax⟩⟩

/-- At infinite topological entropy, upper semicontinuity and the entropy variational equality
give an invariant measure of infinite entropy. -/
theorem exists_invariantProbability_measureEntropy_eq_top [Nonempty X] (hT : Continuous T)
    (husc : UpperSemicontinuousOn (fun η : ProbabilityMeasure X ↦
      (measureEntropy (η : Measure X) T : EReal)) (invariantProbabilities T))
    (hvar : coverEntropy T univ = ⨆ η ∈ invariantProbabilities T,
      (measureEntropy (η : Measure X) T : EReal))
    (htop : coverEntropy T univ = ⊤) :
    ∃ η ∈ invariantProbabilities T, measureEntropy (η : Measure X) T = ∞ := by
  have hzero : topologicalPressure T (0 : C(X, ℝ)) = ⨆ η ∈ invariantProbabilities T,
      (measureEntropy (η : Measure X) T : EReal) + (∫ x, (0 : C(X, ℝ)) x ∂(η : Measure X)) := by
    simpa only [ContinuousMap.coe_zero, topologicalPressure_zero, ContinuousMap.zero_apply,
      integral_zero, EReal.coe_zero, add_zero] using hvar
  obtain ⟨η, hη⟩ := exists_isEquilibriumState hT (0 : C(X, ℝ)) husc hzero
  exact ⟨η, (isEquilibriumState_iff_measureEntropy_eq_top _ htop).1 hη⟩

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

end TauCeti
