/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Probability.Process.SkorokhodSpace.Map.PairwiseSum

/-!
# Checks: vector-valued càdlàg paths tested on pairwise sums of coordinates

These examples apply `Topology.IsInducing.isTightMeasureSet_map_cadlagMap_iff_cadlagMap_add` to
spaces of real sequences. Let `C` be a set of continuous real functions on `E` that is stable under
addition, such as an algebra of functions. If the laws of the paths `h ∘ x` are tight for every
`h ∈ C`, then, for `h₁, h₂, … ∈ C`, so are the laws of the paths `(h₁, …, h_k) ∘ x` in `ℝ^k`, for
every `k`, and those of the paths `(h₁, h₂, …) ∘ x` in `ℕ → ℝ` with its product distance.
-/

open MeasureTheory Set TauCeti Topology

namespace TauCeti.Examples.SkorokhodPairwiseSum

variable {E : Type*} [PseudoEMetricSpace E] {C : Set (E → ℝ)} {S : Set (Measure (Cadlag E))}

-- From tightness for all functions of a set stable under addition to finitely many functions.
example (hC : ∀ h ∈ C, Continuous h) (hadd : ∀ h ∈ C, ∀ h' ∈ C, h + h' ∈ C)
    (hS : ∀ h ∈ C, IsTightMeasureSet (Measure.map (Cadlag.map h) '' S)) {k : ℕ} {g : Fin k → E → ℝ}
    (hg : ∀ i, g i ∈ C) :
    IsTightMeasureSet (Measure.map (Cadlag.map fun e i ↦ g i e) '' S) :=
  (IsInducing.id.isTightMeasureSet_map_cadlagMap_iff_cadlagMap_add
    (f := fun i (u : Fin k → ℝ) ↦ u i) (by simp [range_id']) (continuous_pi fun i ↦ hC _ (hg i))).2
      ⟨fun i ↦ hS _ (hg i), fun i j _ ↦ hS _ (hadd _ (hg i) _ (hg j))⟩

-- The same for a sequence of functions, with the product distance on `ℕ → ℝ`.
example (hC : ∀ h ∈ C, Continuous h) (hadd : ∀ h ∈ C, ∀ h' ∈ C, h + h' ∈ C)
    (hS : ∀ h ∈ C, IsTightMeasureSet (Measure.map (Cadlag.map h) '' S)) {g : ℕ → E → ℝ}
    (hg : ∀ i, g i ∈ C) : letI : MetricSpace (ℕ → ℝ) := PiCountable.metricSpace
    IsTightMeasureSet (Measure.map (Cadlag.map fun e i ↦ g i e) '' S) :=
  letI : MetricSpace (ℕ → ℝ) := PiCountable.metricSpace
  (IsInducing.id.isTightMeasureSet_map_cadlagMap_iff_cadlagMap_add
    (f := fun i (u : ℕ → ℝ) ↦ u i) (by simp [range_id']) (continuous_pi fun i ↦ hC _ (hg i))).2
      ⟨fun i ↦ hS _ (hg i), fun i j _ ↦ hS _ (hadd _ (hg i) _ (hg j))⟩

end TauCeti.Examples.SkorokhodPairwiseSum
