/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.MeasureTheory.Function.EssSup.Basic
import TauCeti.MeasureTheory.Measure.Support

/-!
# Essential suprema on finite products

A lower semicontinuous function on a finite product can be tested on constant tuples,
even when the diagonal has product measure zero.
-/

public section

open MeasureTheory

/-- Restricting a lower semicontinuous function to the diagonal does not increase its
essential supremum when the common marginal gives full measure to its support. -/
theorem LowerSemicontinuous.essSup_diagonal_le_essSup_pi {ι X β : Type*} [Fintype ι]
    [TopologicalSpace X] [MeasurableSpace X] [CompleteLinearOrder β] [TopologicalSpace β]
    [FirstCountableTopology β] [OrderTopology β] {ν : Measure X} [SigmaFinite ν]
    {F : (ι → X) → β} (hF : LowerSemicontinuous F) (hν : ν.support ∈ ae ν) :
    essSup (fun a ↦ F fun _ ↦ a) ν ≤ essSup F (Measure.pi fun _ ↦ ν) := by
  refine essSup_le_of_ae_le _ ?_
  filter_upwards [hν] with a ha
  refine TauCeti.le_essSup_of_lowerSemicontinuousAt (hF _) ?_
  rw [Measure.support_pi]
  exact fun _ _ ↦ ha
