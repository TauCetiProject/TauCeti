/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Dynamics.Entropy.Pressure
public import TauCeti.Dynamics.Ergodic.InvariantProbabilities
public import TauCeti.Dynamics.Ergodic.MeasureEntropy.Basic
import TauCeti.Dynamics.Entropy.Pressure.Perturbation
import TauCeti.Dynamics.Ergodic.MeasureEntropy.Goodwyn
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# Equilibrium states and measures of maximal entropy

An equilibrium state is an invariant probability whose entropy plus mean potential equals
topological pressure. At zero potential it is a measure of maximal entropy. The definitions
use extended real equalities and retain their meaning when the pressure is infinite.
-/

public section

open Dynamics Function MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {X : Type*} [UniformSpace X] [MeasurableSpace X]
  {T : X → X} {φ : X → ℝ} {ν : ProbabilityMeasure X}

/-- An invariant probability whose entropy plus mean potential equals topological pressure. -/
@[expose]
def IsEquilibriumState (T : X → X) (φ : X → ℝ) (ν : ProbabilityMeasure X) : Prop :=
  ν ∈ invariantProbabilities T ∧
    (measureEntropy (ν : Measure X) T : EReal) + (∫ x, φ x ∂(ν : Measure X)) =
      topologicalPressure T φ

/-- An invariant probability whose entropy equals topological entropy. -/
@[expose]
def IsMeasureOfMaximalEntropy (T : X → X) (ν : ProbabilityMeasure X) : Prop :=
  ν ∈ invariantProbabilities T ∧ (measureEntropy (ν : Measure X) T : EReal) = coverEntropy T univ

/-- Measures of maximal entropy are the equilibrium states at zero potential. -/
theorem isMeasureOfMaximalEntropy_iff_isEquilibriumState_zero :
    IsMeasureOfMaximalEntropy T ν ↔ IsEquilibriumState T 0 ν := by
  simp [IsMeasureOfMaximalEntropy, IsEquilibriumState, topologicalPressure_zero]

/-- Adding a constant to an integrable potential preserves its equilibrium states. -/
theorem isEquilibriumState_add_const_iff (hφ : Integrable φ (ν : Measure X)) (c : ℝ) :
    IsEquilibriumState T (fun x ↦ φ x + c) ν ↔ IsEquilibriumState T φ ν := by
  rw [IsEquilibriumState, IsEquilibriumState, topologicalPressure_add_const]
  rw [integral_add hφ (integrable_const c), integral_const, probReal_univ, one_smul,
    EReal.coe_add, ← add_assoc]
  simp only [add_comm _ (c : EReal), (EReal.addLECancellable_coe c).inj_right]

section Compact

variable [CompactSpace X] [BorelSpace X]

/-- A continuous coboundary leaves the equilibrium predicate unchanged on a compact space. -/
theorem isEquilibriumState_add_coboundary_iff (φ ψ : C(X, ℝ)) :
    IsEquilibriumState T (φ + (ψ ∘ T - ψ)) ν ↔ IsEquilibriumState T φ ν := by
  rw [IsEquilibriumState, IsEquilibriumState,
    topologicalPressure_add_coboundary_continuousMap]
  apply and_congr_right
  intro hn
  have hT := mem_invariantProbabilities.1 hn
  have hψ : Integrable ψ (ν : Measure X) := ψ.integrable _
  have hψT : Integrable (ψ ∘ T) (ν : Measure X) := hT.integrable_comp_of_integrable hψ
  have hint : (∫ x, (ψ ∘ T) x ∂(ν : Measure X)) = ∫ x, ψ x ∂(ν : Measure X) := by
    simp only [Function.comp_apply]
    rw [← integral_map hT.measurable.aemeasurable ψ.continuous.aestronglyMeasurable, hT.map_eq]
  rw [integral_add' (φ.integrable _) (hψT.sub hψ), integral_sub' hψT hψ, hint, sub_self, add_zero]

/-- Adding a continuous coboundary and a constant preserves the equilibrium states. -/
theorem isEquilibriumState_add_coboundary_add_const_iff (φ ψ : C(X, ℝ)) (c : ℝ) :
    IsEquilibriumState T (fun x ↦ φ x + (ψ (T x) - ψ x) + c) ν ↔
      IsEquilibriumState T φ ν := by
  by_cases hν : ν ∈ invariantProbabilities T
  · have hψ := ψ.integrable (ν : Measure X)
    have hψT := (mem_invariantProbabilities.1 hν).integrable_comp_of_integrable hψ
    exact (isEquilibriumState_add_const_iff
      ((φ.integrable _).add (hψT.sub hψ)) c).trans (isEquilibriumState_add_coboundary_iff φ ψ)
  · simp [IsEquilibriumState, hν]

omit [BorelSpace X] in
/-- At infinite topological entropy, the equilibrium states of any continuous potential are
exactly the invariant measures of infinite entropy. -/
theorem isEquilibriumState_iff_measureEntropy_eq_top (φ : C(X, ℝ))
    (htop : coverEntropy T univ = ⊤) :
    IsEquilibriumState T φ ν ↔
      ν ∈ invariantProbabilities T ∧ measureEntropy (ν : Measure X) T = ∞ := by
  rw [IsEquilibriumState, (topologicalPressure_continuousMap_eq_top_iff T φ).2 htop,
    EReal.add_coe_eq_top_iff, EReal.coe_ennreal_eq_top_iff]

variable [(ν : Measure X).WeaklyRegular]

/-- If topological entropy is finite, so is the entropy of any invariant probability. -/
theorem measureEntropy_ne_top_of_coverEntropy_lt_top (hT : Continuous T)
    (hν : ν ∈ invariantProbabilities T) (hfinite : coverEntropy T univ < ⊤) :
    measureEntropy (ν : Measure X) T ≠ ∞ := by
  have he := (measureEntropy_le_coverEntropy (mem_invariantProbabilities.1 hν) hT).trans_lt hfinite
  intro h
  rw [h, EReal.coe_ennreal_top] at he
  exact lt_irrefl _ he

omit [BorelSpace X] [MeasurableSpace X] in
private theorem topologicalPressure_ne_bot_of_nonempty [Nonempty X] (φ : C(X, ℝ)) :
    topologicalPressure T φ ≠ ⊥ := by
  apply topologicalPressure_ne_bot_of_abs_sub_le (ψ := (0 : X → ℝ)) (c := ‖φ‖)
  · intro x
    change |φ x - 0| ≤ ‖φ‖
    simpa only [sub_zero, ← Real.norm_eq_abs] using φ.norm_coe_le_norm x
  · rw [topologicalPressure_zero]
    exact (EReal.bot_lt_zero.trans_le (coverEntropy_nonneg T univ_nonempty)).ne'

/-- Under finite topological entropy, the equilibrium-state equality is equivalent to equality
of the corresponding finite real values. -/
theorem isEquilibriumState_iff_toReal (hT : Continuous T) (φ : C(X, ℝ))
    (hfinite : coverEntropy T univ < ⊤) :
    IsEquilibriumState T φ ν ↔ ν ∈ invariantProbabilities T ∧
      (measureEntropy (ν : Measure X) T).toReal + (∫ x, φ x ∂(ν : Measure X)) =
        (topologicalPressure T φ).toReal := by
  rw [IsEquilibriumState]
  apply and_congr_right
  intro hν
  have hX : Nonempty X := nonempty_of_isProbabilityMeasure (ν : Measure X)
  have he := measureEntropy_ne_top_of_coverEntropy_lt_top hT hν hfinite
  have hp : topologicalPressure T φ ≠ ⊤ := fun h ↦
    hfinite.ne ((topologicalPressure_continuousMap_eq_top_iff T φ).1 h)
  rw [← EReal.coe_ennreal_toReal he, ← EReal.coe_add,
    ← EReal.coe_toReal hp (topologicalPressure_ne_bot_of_nonempty φ),
    EReal.coe_eq_coe_iff, EReal.toReal_coe]

/-- Under finite topological entropy, the maximal-entropy equality is equivalent to equality
of the corresponding finite real values. -/
theorem isMeasureOfMaximalEntropy_iff_toReal (hT : Continuous T)
    (hfinite : coverEntropy T univ < ⊤) :
    IsMeasureOfMaximalEntropy T ν ↔ ν ∈ invariantProbabilities T ∧
      (measureEntropy (ν : Measure X) T).toReal = (coverEntropy T univ).toReal := by
  rw [IsMeasureOfMaximalEntropy]
  apply and_congr_right
  intro hν
  have hX : Nonempty X := nonempty_of_isProbabilityMeasure (ν : Measure X)
  have hbot := (EReal.bot_lt_zero.trans_le (coverEntropy_nonneg T univ_nonempty)).ne'
  rw [← EReal.coe_ennreal_toReal (measureEntropy_ne_top_of_coverEntropy_lt_top hT hν hfinite),
    ← EReal.coe_toReal hfinite.ne hbot, EReal.coe_eq_coe_iff, EReal.toReal_coe]

omit [(ν : Measure X).WeaklyRegular] in
/-- Under finite topological entropy, the real form of the variational pressure formula is
the supremum of the real free energies. -/
theorem topologicalPressure_toReal_eq_sSup_of_variational [T2Space X] [Nonempty X]
    (hT : Continuous T) (φ : C(X, ℝ))
    (hreg : ∀ η : ProbabilityMeasure X, (η : Measure X).WeaklyRegular)
    (hfinite : coverEntropy T univ < ⊤)
    (hvar : topologicalPressure T φ = ⨆ η ∈ invariantProbabilities T,
      (measureEntropy (η : Measure X) T : EReal) + (∫ x, φ x ∂(η : Measure X))) :
    (topologicalPressure T φ).toReal =
      sSup ((fun η : ProbabilityMeasure X ↦
        (measureEntropy (η : Measure X) T).toReal + (∫ x, φ x ∂(η : Measure X))) ''
          invariantProbabilities T) := by
  let f (η : ProbabilityMeasure X) :=
    (measureEntropy (η : Measure X) T).toReal + (∫ x, φ x ∂(η : Measure X))
  let p := (topologicalPressure T φ).toReal
  have hp : (p : EReal) = topologicalPressure T φ :=
    EReal.coe_toReal (fun h ↦ hfinite.ne ((topologicalPressure_continuousMap_eq_top_iff T φ).1 h))
      (topologicalPressure_ne_bot_of_nonempty φ)
  have hf (η : ProbabilityMeasure X) (hη : η ∈ invariantProbabilities T) :
      (f η : EReal) =
        (measureEntropy (η : Measure X) T : EReal) + (∫ x, φ x ∂(η : Measure X)) := by
    let _ := hreg η
    dsimp only [f]
    rw [EReal.coe_add, EReal.coe_ennreal_toReal
      (measureEntropy_ne_top_of_coverEntropy_lt_top hT hη hfinite)]
  have hle (η : ProbabilityMeasure X) (hη : η ∈ invariantProbabilities T) : f η ≤ p := by
    rw [← EReal.coe_le_coe_iff, hf η hη, hp, hvar]
    exact le_iSup₂_of_le η hη le_rfl
  have hb : BddAbove (f '' invariantProbabilities T) :=
    ⟨p, forall_mem_image.2 hle⟩
  apply le_antisymm
  · rw [← EReal.coe_le_coe_iff, hp, hvar]
    refine iSup₂_le fun η hη ↦ ?_
    rw [← hf η hη, EReal.coe_le_coe_iff]
    exact le_csSup hb (mem_image_of_mem _ hη)
  · exact csSup_le ((invariantProbabilities_nonempty hT).image f) (forall_mem_image.2 hle)

end Compact

end TauCeti
