/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Normed.Module.Ball.Retraction

/-!
# Lipschitz extensions with values in a closed ball

A Lipschitz map from a subset into a closed ball in a finite-dimensional real normed space
has a global Lipschitz extension with values in the same ball. This combines
`LipschitzOnWith.extend_finite_dimension` with `TauCeti.lipschitzWith_centeredRadialRetraction`,
at the cost of a factor of two in the extension constant. It allows extending partial selections
while retaining a uniform bound on their values.
-/

public noncomputable section

open Metric Set
open scoped NNReal

/-- A Lipschitz map on a subset with values in a closed ball in a finite-dimensional real normed
space extends to the whole domain with values in the same ball, at the cost of twice the
finite-dimensional Lipschitz extension constant. -/
theorem LipschitzOnWith.extend_bounded_finite_dimension
    {X F : Type*} [PseudoMetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {s : Set X} {f : X → F} {L : ℝ≥0}
    (hf : LipschitzOnWith L f s) {c : F} {q : ℝ} (hq : 0 ≤ q)
    (hball : MapsTo f s (closedBall c q)) :
    ∃ u : X → F, LipschitzWith (2 * (lipschitzExtensionConstant F * L)) u ∧
      EqOn u f s ∧ MapsTo u univ (closedBall c q) := by
  obtain ⟨g, hg, he⟩ := hf.extend_finite_dimension
  refine ⟨TauCeti.centeredRadialRetraction c q ∘ g,
    (TauCeti.lipschitzWith_centeredRadialRetraction hq).comp hg, ?_, ?_⟩
  · intro x hx
    rw [Function.comp_apply, ← he hx]
    exact TauCeti.centeredRadialRetraction_of_mem_closedBall (hball hx)
  · intro x _
    exact TauCeti.centeredRadialRetraction_mem_closedBall hq (g x)
