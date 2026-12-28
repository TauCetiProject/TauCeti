/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Mod0MeasureIso
public import TauCeti.MeasureTheory.Measure.NullMeasurable

/-!
# Mod-zero isomorphisms of completed measures

A mod-zero isomorphism between two measures is, with the same two maps, a mod-zero isomorphism
between their completions: measure-preserving maps stay measurable and measure preserving for the
completed σ-algebras, and completing a measure does not change its null sets. Completing a complete
measure changes nothing, so the identity is a mod-zero isomorphism between its completion and
itself; applied to `μ.completion`, this identifies the completion of `μ.completion` with
`μ.completion`.

These are the comparisons needed to work with measures only through their completions, as in the
definition of a standard probability space.

## Main declarations

* `TauCeti.Mod0MeasureIso.completion`: a mod-zero isomorphism of the completions.
* `TauCeti.Mod0MeasureIso.completionId`: the identity, from the completion of a complete measure
  to the measure.
-/

public section

open MeasureTheory

namespace TauCeti.Mod0MeasureIso

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}

/-- A mod-zero isomorphism between two measures is, with the same maps, a mod-zero isomorphism
between their completions. -/
def completion (e : Mod0MeasureIso α β μ ν) :
    Mod0MeasureIso (NullMeasurableSpace α μ) (NullMeasurableSpace β ν) μ.completion
      ν.completion :=
  ofMeasurePreserving e.measurePreserving.completion e.measurePreserving_invFun.completion
    (by rw [Measure.ae_completion]; exact e.left_inv_ae)
    (by rw [Measure.ae_completion]; exact e.right_inv_ae)

@[simp]
theorem completion_toFun (e : Mod0MeasureIso α β μ ν) : e.completion.toFun = e.toFun :=
  ofMeasurePreserving_toFun _ _ _ _

@[simp]
theorem completion_invFun (e : Mod0MeasureIso α β μ ν) : e.completion.invFun = e.invFun :=
  ofMeasurePreserving_invFun _ _ _ _

/-- For a complete measure `μ`, the identity is a mod-zero isomorphism from `μ.completion` to
`μ`. -/
def completionId (μ : Measure α) [μ.IsComplete] :
    Mod0MeasureIso (NullMeasurableSpace α μ) α μ.completion μ :=
  ofMeasurePreserving (Measure.measurePreserving_id_completion μ)
    (Measure.measurePreserving_id_completion_symm μ) (ae_of_all _ fun _ ↦ rfl)
    (ae_of_all _ fun _ ↦ rfl)

@[simp]
theorem completionId_toFun (μ : Measure α) [μ.IsComplete] : (completionId μ).toFun = id :=
  ofMeasurePreserving_toFun _ _ _ _

@[simp]
theorem completionId_invFun (μ : Measure α) [μ.IsComplete] : (completionId μ).invFun = id :=
  ofMeasurePreserving_invFun _ _ _ _

end TauCeti.Mod0MeasureIso
