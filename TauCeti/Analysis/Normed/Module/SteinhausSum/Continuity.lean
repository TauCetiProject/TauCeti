/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.SteinhausSum.Basic
public import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Recovering pointwise Rademacher bounds by continuity

For a strongly continuous family of operators, an almost-everywhere Rademacher bound on an
open parameter set holds everywhere if the parameter measure is positive on nonempty open
sets. The operator index may be arbitrary. The result recovers bounds at exceptional parameter
values without enlarging the constant, for example at derivative cuts of a continuous symbol.
-/

public noncomputable section

open MeasureTheory MeasureTheory.Measure Set
open scoped NNReal

namespace TauCeti

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- An almost-everywhere Rademacher bound for a strongly continuous operator family holds
at every point of an open set, when the parameter measure is positive on nonempty open sets.
No countability assumption on the operator index is needed. -/
theorem radBound_range_of_ae {α κ : Type*} [TopologicalSpace α] [MeasurableSpace α]
    {μ : Measure α} [μ.IsOpenPosMeasure] {U : Set α} (hU : IsOpen U)
    {p : ℝ} (hp : 1 ≤ p) {C : ℝ≥0} {A : κ → α → X →L[ℂ] Y}
    (hA : ∀ i x, ContinuousOn (fun t ↦ A i t x) U)
    (h : ∀ᵐ t ∂μ.restrict U, RadBound p (range (fun i ↦ A i t)) C) :
    ∀ t ∈ U, RadBound p (range (fun i ↦ A i t)) C := by
  classical
  intro t ht
  rw [radBound_iff]
  intro n T x hT
  choose k hk using hT
  have hc : ContinuousOn (fun u ↦ steinhausMoment p (fun j ↦ A (k j) u (x j))) U :=
    (continuous_steinhausMoment hp n).comp_continuousOn <|
      continuousOn_pi.mpr fun j ↦ hA (k j) (x j)
  have heq : (fun u ↦ min (steinhausMoment p (fun j ↦ A (k j) u (x j)))
      (C * steinhausMoment p x)) =ᵐ[μ.restrict U]
      (fun u ↦ steinhausMoment p (fun j ↦ A (k j) u (x j))) := by
    filter_upwards [h] with u hu
    exact min_eq_left ((radBound_iff.mp hu) n _ x fun j ↦ mem_range_self (k j))
  have he := eqOn_open_of_ae_eq heq hU (hc.inf continuousOn_const) hc ht
  rw [min_eq_left_iff] at he
  simpa only [hk] using he

end TauCeti
