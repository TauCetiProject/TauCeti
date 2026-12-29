/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.GraphStep.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import TauCeti.Analysis.Calculus.ContDiff.LinearIsometry

/-!
# Smooth maps into a weak-derivative graph space

The graph space `TauCeti.WeakDerivStep` of a weak derivative is a closed subspace of a product, so
a map into it is smooth exactly when its two components, the point of the base space and the weak
derivative, are smooth. This is how nonlinear operators into Sobolev spaces are shown to be smooth:
the condition that one component is the weak derivative of the other imposes nothing on the
derivatives.
-/

public section

open MeasureTheory TopologicalSpace
open scoped ContDiff ENNReal

namespace TauCeti.WeakDerivStep

variable {E F X Y : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [OpensMeasurableSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {μ : Measure E} [IsFiniteMeasureOnCompacts μ] {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {base : X →L[ℝ] Lp F p (μ.restrict Ω)}

/-- A map into a weak-derivative graph space is `C^n`, `n ≤ ∞`, exactly when its preceding
component and its weak derivative are. -/
theorem contDiffAt_iff_prev_weakFDeriv {n : ℕ∞} {g : Y → WeakDerivStep μ Ω p base} {y : Y} :
    ContDiffAt ℝ n g y ↔ ContDiffAt ℝ n (fun z ↦ prev base (g z)) y ∧
      ContDiffAt ℝ n (fun z ↦ weakFDeriv base (g z)) y := by
  simp only [← prevL_apply, ← weakFDerivL_apply]
  refine ⟨fun h ↦ ⟨(prevL base).contDiff.contDiffAt.comp y h,
    (weakFDerivL base).contDiff.contDiffAt.comp y h⟩, fun h ↦ ?_⟩
  refine ContDiffAt.of_subtypeVal_comp (weakDerivStepSubmodule μ Ω p base).isClosed ?_
  refine ((WithLp.prodContinuousLinearEquiv 2 ℝ X _).symm.contDiff.contDiffAt.comp y
    (h.1.prodMk h.2)).congr_of_eventuallyEq (.of_forall fun z ↦ ?_)
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · simp [prev_coe]
  · simp [weakFDeriv_coe]

end TauCeti.WeakDerivStep
