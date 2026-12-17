/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Haar.Differentiable
import TauCeti.Topology.EMetricSpace.Lipschitz

/-!
# Lusin's property (N) for Lipschitz and differentiable maps

For maps from a finite-dimensional real normed space to a real normed space of at least
the same finite rank, the following results give Lusin's property (N) for additive Haar measures.

* `LipschitzOnWith.hasLusinN` specializes `LocallyLipschitzOn.hasLusinN` from
  `TauCeti.MeasureTheory.Measure.Haar.Lipschitz` to a single Lipschitz constant on the set.
* `DifferentiableOn.hasLusinN` applies to maps differentiable on the set.

This applies in particular to changes of parameter on the real line.
-/

public section

open MeasureTheory Module TauCeti
open scoped NNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [MeasurableSpace F] {f : E → F} {s : Set E}

variable [BorelSpace E] [BorelSpace F]

/-- A map Lipschitz on `s` has Lusin's property (N) for additive Haar measures
if the target has at least the finite rank of the finite-dimensional source. -/
theorem LipschitzOnWith.hasLusinN {K : ℝ≥0} (hf : LipschitzOnWith K f s)
    (hdim : finrank ℝ E ≤ finrank ℝ F := by rfl)
    (μ : Measure E := by volume_tac) (ν : Measure F := by volume_tac)
    [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure] : HasLusinN f s μ ν :=
  hf.locallyLipschitzOn.hasLusinN hdim μ ν

/-- A map differentiable on `s` has Lusin's property (N) for additive Haar measures
if the target has at least the finite rank of the finite-dimensional source. -/
theorem DifferentiableOn.hasLusinN (hf : DifferentiableOn ℝ f s)
    (hdim : finrank ℝ E ≤ finrank ℝ F := by rfl)
    (μ : Measure E := by volume_tac) (ν : Measure F := by volume_tac)
    [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure] : HasLusinN f s μ ν :=
  hasLusinN_of_finiteDimensional_target hdim fun _ ↦
    hasLusinN_def.mpr fun _ ht ↦ (hf.mono ht).addHaar_image_eq_zero μ ν hdim
