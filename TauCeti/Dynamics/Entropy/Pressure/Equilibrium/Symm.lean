/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homeomorph.Defs
public import TauCeti.Dynamics.Entropy.Pressure.Equilibrium.Basic
import TauCeti.Dynamics.Ergodic.MeasureEntropy.Iterate
import TauCeti.Dynamics.Ergodic.MeasureEntropy.Pressure.Variational
import TauCeti.Dynamics.TopologicalEntropy.Inverse

/-!
# Equilibrium states of a homeomorphism and of its inverse

A homeomorphism `h` and its inverse have the same invariant probabilities
(`Homeomorph.invariantProbabilities_symm`), with the same entropies, and the same topological
entropy. So they have the same measures of maximal entropy
(`Homeomorph.isMeasureOfMaximalEntropy_symm`). On a compact metric space the variational principle
gives them the same pressure, hence the same equilibrium states, for every continuous potential
(`Homeomorph.topologicalPressure_symm`, `Homeomorph.isEquilibriumState_symm`). None of these
statements assumes that the entropy is finite.
-/

public section

open Dynamics MeasureTheory Set TauCeti
open scoped ENNReal

namespace Homeomorph

section Invariant

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  {ν : ProbabilityMeasure X}

/-- A homeomorphism and its inverse have the same invariant probabilities. -/
theorem invariantProbabilities_symm (h : X ≃ₜ X) :
    invariantProbabilities h.symm = invariantProbabilities h := by
  ext ν
  simp only [mem_invariantProbabilities]
  exact ⟨fun hν ↦ hν.symm h.symm.toMeasurableEquiv, fun hν ↦ hν.symm h.toMeasurableEquiv⟩

/-- An invariant probability of a homeomorphism has the same entropy for the inverse. -/
theorem measureEntropy_symm_of_mem (h : X ≃ₜ X) (hν : ν ∈ invariantProbabilities h) :
    measureEntropy (ν : Measure X) h.symm = measureEntropy (ν : Measure X) h :=
  measureEntropy_symm h.toMeasurableEquiv (mem_invariantProbabilities.1 hν)

end Invariant

/-- **A homeomorphism and its inverse have the same measures of maximal entropy.** The topological
entropy may be infinite. -/
theorem isMeasureOfMaximalEntropy_symm {X : Type*} [UniformSpace X] [MeasurableSpace X]
    [BorelSpace X] (h : X ≃ₜ X) {ν : ProbabilityMeasure X} :
    IsMeasureOfMaximalEntropy h.symm ν ↔ IsMeasureOfMaximalEntropy h ν := by
  rw [isMeasureOfMaximalEntropy_def, isMeasureOfMaximalEntropy_def, h.invariantProbabilities_symm,
    h.coverEntropy_symm_univ]
  exact and_congr_right fun hν ↦ by rw [h.measureEntropy_symm_of_mem hν]

variable {X : Type*} [MetricSpace X] [CompactSpace X] {φ : X → ℝ}

/-- A homeomorphism of a compact metric space and its inverse have the same pressure for every
continuous potential. -/
theorem topologicalPressure_symm (h : X ≃ₜ X) (hφ : Continuous φ) :
    topologicalPressure h.symm φ = topologicalPressure h φ := by
  let : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  rw [topologicalPressure_eq_iSup_measureEntropy_add_integral h.symm.continuous hφ,
    topologicalPressure_eq_iSup_measureEntropy_add_integral h.continuous hφ,
    h.invariantProbabilities_symm]
  exact iSup_congr fun ν ↦ iSup_congr fun hν ↦ by rw [h.measureEntropy_symm_of_mem hν]

/-- A homeomorphism of a compact metric space and its inverse have the same equilibrium states for
every continuous potential. -/
theorem isEquilibriumState_symm [MeasurableSpace X] [BorelSpace X] (h : X ≃ₜ X)
    (hφ : Continuous φ) {ν : ProbabilityMeasure X} :
    IsEquilibriumState h.symm φ ν ↔ IsEquilibriumState h φ ν := by
  rw [isEquilibriumState_def, isEquilibriumState_def, h.invariantProbabilities_symm,
    h.topologicalPressure_symm hφ]
  exact and_congr_right fun hν ↦ by rw [h.measureEntropy_symm_of_mem hν]

end Homeomorph
