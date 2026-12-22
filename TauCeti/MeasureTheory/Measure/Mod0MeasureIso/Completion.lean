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
completed σ-algebras, and completing a measure does not change its null sets. Completing a second
time changes nothing either, so the identity is a mod-zero isomorphism between the completion of
`μ.completion` and `μ.completion`.

These are the comparisons needed to work with measures only through their completions, as in the
definition of a standard probability space.

## Main declarations

* `TauCeti.Mod0MeasureIso.completion`: a mod-zero isomorphism of the completions.
* `TauCeti.Mod0MeasureIso.completionCompletion`: the identity, from the completion of
  `μ.completion` to `μ.completion`.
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
    e.left_inv_ae e.right_inv_ae

@[simp]
theorem completion_toFun (e : Mod0MeasureIso α β μ ν) : e.completion.toFun = e.toFun :=
  ofMeasurePreserving_toFun _ _ _ _

@[simp]
theorem completion_invFun (e : Mod0MeasureIso α β μ ν) : e.completion.invFun = e.invFun :=
  ofMeasurePreserving_invFun _ _ _ _

/-- The identity is a mod-zero isomorphism from the completion of `μ.completion` to
`μ.completion`. -/
def completionCompletion (μ : Measure α) :
    Mod0MeasureIso (NullMeasurableSpace (NullMeasurableSpace α μ) μ.completion)
      (NullMeasurableSpace α μ) μ.completion.completion μ.completion :=
  ofMeasurePreserving Measure.measurePreserving_id_completion_completion
    Measure.measurePreserving_id_completion_completion_symm (ae_of_all _ fun _ ↦ rfl)
    (ae_of_all _ fun _ ↦ rfl)

@[simp]
theorem completionCompletion_toFun (μ : Measure α) : (completionCompletion μ).toFun = id :=
  ofMeasurePreserving_toFun _ _ _ _

@[simp]
theorem completionCompletion_invFun (μ : Measure α) :
    (completionCompletion μ).invFun = id :=
  ofMeasurePreserving_invFun _ _ _ _

end TauCeti.Mod0MeasureIso
