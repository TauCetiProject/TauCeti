/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Composing essentially bounded functions with continuous functions

A function in `L^∞` takes its values almost everywhere in a fixed closed ball
(`MeasureTheory.MemLp.ae_mem_closedBall_of_eLpNorm_top_le`). In a proper space this ball is compact,
so a continuous function is bounded on it, and composition with a continuous function maps `L^∞`
into `L^∞` (`Continuous.comp_memLp_top`). Neither a growth bound on the continuous function nor
finiteness of the measure is needed.
-/

public section

open MeasureTheory
open scoped ENNReal

variable {α E F : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E]
  [NormedAddCommGroup F]

/-- A function in `L^∞` takes its values almost everywhere in the closed ball whose radius is any
finite bound of its norm. -/
theorem MeasureTheory.MemLp.ae_mem_closedBall_of_eLpNorm_top_le {u : α → E} {C : ℝ≥0∞}
    (hu : MemLp u ∞ μ) (hC : C ≠ ∞) (huC : eLpNorm u ∞ μ ≤ C) :
    ∀ᵐ x ∂μ, u x ∈ Metric.closedBall (0 : E) C.toReal := by
  filter_upwards [ae_le_lpNorm_exponent_top hu] with x hx
  rw [← toReal_eLpNorm] at hx
  exact mem_closedBall_zero_iff.2 (hx.trans (ENNReal.toReal_mono hC huC))

/-- A continuous function on a proper space maps `L^∞` into `L^∞`. -/
theorem Continuous.comp_memLp_top [ProperSpace E] {g : E → F} (hg : Continuous g) {u : α → E}
    (hu : MemLp u ∞ μ) : MemLp (fun x ↦ g (u x)) ∞ μ := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E)
    (eLpNorm u ∞ μ).toReal).exists_bound_of_continuousOn hg.continuousOn
  exact memLp_top_of_bound (hg.comp_aestronglyMeasurable hu.aestronglyMeasurable) M
    ((hu.ae_mem_closedBall_of_eLpNorm_top_le hu.eLpNorm_ne_top le_rfl).mono fun x hx ↦ hM _ hx)
