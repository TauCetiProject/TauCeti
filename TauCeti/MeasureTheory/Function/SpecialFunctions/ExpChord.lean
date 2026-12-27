/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import TauCeti.Analysis.SpecialFunctions.Exp.Chord
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Measurability of exponential chord coefficients

The piecewise affine chord coefficients `Real.expChordIntercept` and `Real.expChordSlope` are Borel
measurable in their three real arguments.

## Main results

* `Measurable.expChordIntercept`: `Real.expChordIntercept` is Borel measurable in its three
  arguments.
* `Measurable.expChordSlope`: `Real.expChordSlope` is Borel measurable in its three arguments.
-/

public section

/-- `Real.expChordIntercept` is Borel measurable in its three arguments. -/
@[fun_prop]
protected theorem Measurable.expChordIntercept {α : Type*} [MeasurableSpace α] {d c₁ c₂ : α → ℝ}
    (hd : Measurable d) (hc₁ : Measurable c₁) (hc₂ : Measurable c₂) :
    Measurable fun x ↦ Real.expChordIntercept (d x) (c₁ x) (c₂ x) := by
  simp_rw [Real.expChordIntercept_def]
  exact Measurable.ite (measurableSet_lt hc₂ hc₁) measurable_const
    (Measurable.ite (measurableSet_lt hc₁ hc₂) (by fun_prop) (by fun_prop))

/-- `Real.expChordSlope` is Borel measurable in its three arguments. -/
@[fun_prop]
protected theorem Measurable.expChordSlope {α : Type*} [MeasurableSpace α] {d c₁ c₂ : α → ℝ}
    (hd : Measurable d) (hc₁ : Measurable c₁) (hc₂ : Measurable c₂) :
    Measurable fun x ↦ Real.expChordSlope (d x) (c₁ x) (c₂ x) := by
  simp_rw [Real.expChordSlope_def]
  exact Measurable.ite (measurableSet_lt hc₂ hc₁) measurable_const
    (Measurable.ite (measurableSet_lt hc₁ hc₂) (by fun_prop) (by fun_prop))
