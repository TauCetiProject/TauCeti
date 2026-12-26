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

/-- Adding the mean of a continuous potential preserves upper semicontinuity of entropy on any set
of probabilities, including at measures of infinite entropy. -/
theorem upperSemicontinuousOn_measureEntropy_add_integral (φ : C(X, ℝ))
    {s : Set (ProbabilityMeasure X)}
    (husc : UpperSemicontinuousOn (fun η : ProbabilityMeasure X ↦
      (measureEntropy (η : Measure X) T : EReal)) s) :
    UpperSemicontinuousOn (fun η : ProbabilityMeasure X ↦
      (measureEntropy (η : Measure X) T : EReal) + (∫ x, φ x ∂(η : Measure X))) s := by
  have hcont := continuous_coe_real_ereal.comp
    (ProbabilityMeasure.continuous_integral_of_compactSpace φ)
  exact husc.add' (hcont.upperSemicontinuous.upperSemicontinuousOn _) fun _ _ ↦
    EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))

/-- If entropy is upper semicontinuous on a compact set `s` of probabilities, the members of `s` at
which entropy plus the mean of a continuous potential attains its supremum over `s` form a compact
set. -/
theorem isCompact_setOf_measureEntropy_add_integral_eq_iSup (φ : C(X, ℝ))
    {s : Set (ProbabilityMeasure X)} (hs : IsCompact s)
    (husc : UpperSemicontinuousOn (fun η : ProbabilityMeasure X ↦
      (measureEntropy (η : Measure X) T : EReal)) s) :
    IsCompact {η | η ∈ s ∧
      (measureEntropy (η : Measure X) T : EReal) + (∫ x, φ x ∂(η : Measure X)) =
        ⨆ μ ∈ s, (measureEntropy (μ : Measure X) T : EReal) + (∫ x, φ x ∂(μ : Measure X))} := by
  let F (η : ProbabilityMeasure X) :=
    (measureEntropy (η : Measure X) T : EReal) + (∫ x, φ x ∂(η : Measure X))
  have heq : {η | η ∈ s ∧ F η = ⨆ μ ∈ s, F μ} = s ∩ F ⁻¹' Ici (⨆ μ ∈ s, F μ) := by
    ext η
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Ici]
    exact and_congr_right fun hη ↦
      ⟨fun h ↦ h.ge, fun h ↦ le_antisymm (le_iSup₂_of_le η hη le_rfl) h⟩
  rw [heq]
  exact (upperSemicontinuousOn_measureEntropy_add_integral φ husc).isCompact_inter_preimage_Ici hs _

/-- If entropy is upper semicontinuous on a nonempty compact set `s` of probabilities, entropy plus
the mean of a continuous potential attains its supremum over `s`. -/
theorem exists_measureEntropy_add_integral_eq_iSup (φ : C(X, ℝ))
    {s : Set (ProbabilityMeasure X)} (hs : IsCompact s) (hne : s.Nonempty)
    (husc : UpperSemicontinuousOn (fun η : ProbabilityMeasure X ↦
      (measureEntropy (η : Measure X) T : EReal)) s) :
    ∃ η ∈ s, (measureEntropy (η : Measure X) T : EReal) + (∫ x, φ x ∂(η : Measure X)) =
      ⨆ μ ∈ s, (measureEntropy (μ : Measure X) T : EReal) + (∫ x, φ x ∂(μ : Measure X)) := by
  obtain ⟨η, hη, hmax⟩ :=
    (upperSemicontinuousOn_measureEntropy_add_integral φ husc).exists_isMaxOn hne hs
  exact ⟨η, hη, le_antisymm (le_iSup₂_of_le η hη le_rfl) (iSup₂_le (isMaxOn_iff.1 hmax))⟩

end

variable [BorelSpace X] [T2Space X] [HasOuterApproxClosed X]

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
    IsCompact {η | IsEquilibriumState S ψ η} := by
  have h := isCompact_setOf_measureEntropy_add_integral_eq_iSup ψ
    (isCompact_invariantProbabilities hS) husc
  rw [← topologicalPressure_eq_iSup_measureEntropy_add_integral hS ψ.continuous] at h
  simpa only [isEquilibriumState_def] using h

/-- On a nonempty compact metric space, upper semicontinuity of entropy gives an equilibrium
state for each continuous potential. -/
theorem exists_isEquilibriumState [Nonempty Y] (hS : Continuous S) (ψ : C(Y, ℝ))
    (husc : UpperSemicontinuousOn (fun η : ProbabilityMeasure Y ↦
      (measureEntropy (η : Measure Y) S : EReal)) (invariantProbabilities S)) :
    ∃ η, IsEquilibriumState S ψ η := by
  obtain ⟨η, hη, h⟩ := exists_measureEntropy_add_integral_eq_iSup ψ
    (isCompact_invariantProbabilities hS) (invariantProbabilities_nonempty hS) husc
  exact ⟨η, isEquilibriumState_def.2 ⟨hη,
    h.trans (topologicalPressure_eq_iSup_measureEntropy_add_integral hS ψ.continuous).symm⟩⟩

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
