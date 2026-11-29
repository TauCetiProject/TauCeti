/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.MeasureTheory.Function.MemLpLoc.Basic
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Examples

/-!
# Counterexamples for local `Lᵖ` membership

On the non-separable Hilbert space `lp (fun _ : ℝ => ℝ) 2`, the unit-norm map
`x ↦ lp.single 2 x 1` composes with every continuous linear functional to an almost-everywhere
zero function (`ContinuousLinearMap.comp_lpSingle_ae_eq_zero`), yet fails Bochner strong
measurability on every set of positive measure
(`TauCeti.not_aestronglyMeasurable_restrict_lpSingle`), so it lies in no `TauCeti.MemLpLoc p U`
whenever `interior U` is nonempty (`TauCeti.not_memLpLoc_lpSingle`).
-/

public noncomputable section

open MeasureTheory Metric

namespace TauCeti

/-- **Strong measurability counterexample in a non-separable Banach space.** Although
`x ↦ lp.single 2 x 1` on `lp (fun _ : ℝ => ℝ) 2` has unit norm everywhere (`lp.norm_single`)
and composes with every continuous linear functional to an almost-everywhere zero function
(`ContinuousLinearMap.comp_lpSingle_ae_eq_zero`), it fails Bochner strong measurability on every
subset of positive measure (`TauCeti.not_aestronglyMeasurable_restrict_lpSingle`) and
therefore lies in no `MemLpLoc p U` whenever `interior U` is nonempty. -/
theorem not_memLpLoc_lpSingle {p : ENNReal} {U : Set ℝ} (hU : (interior U).Nonempty) :
    ¬ MemLpLoc p U (fun x : ℝ => lp.single (E := fun _ : ℝ => ℝ) 2 x (1 : ℝ)) := by
  intro h
  obtain ⟨x₀, hx₀⟩ := hU
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 isOpen_interior x₀ hx₀
  set K : Set ℝ := closedBall x₀ (r / 2)
  have hKU : K ⊆ U := (closedBall_subset_ball (by linarith)).trans (hrU.trans interior_subset)
  exact not_aestronglyMeasurable_restrict_lpSingle (measure_closedBall_pos volume x₀ (half_pos hr))
    (memLpLoc_iff.1 h K hKU (isCompact_closedBall x₀ _)).aestronglyMeasurable

end TauCeti
