/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Continuous densities on an open set

A measure determines its density only almost everywhere. Two densities that are continuous on an
open set `U` and present the same measure on `U` are nevertheless equal at every point of `U`, when
the reference measure is σ-finite and positive on nonempty open sets. This is how an identity of
measures yields an identity of functions at every point, such as the agreement of the densities of
a measure on a manifold in two overlapping charts. The cases of densities continuous on the whole
space are `MeasureTheory.withDensity_eq_iff_of_continuous` and
`MeasureTheory.continuous_eq_of_withDensity_ofReal_eq`.

## Main results

* `MeasureTheory.withDensity_restrict_eq_iff_eqOn`: densities with values in `ℝ≥0∞` that are
  continuous on an open set present the same measure there exactly when they are equal there.
* `MeasureTheory.eqOn_of_withDensity_ofReal_eq`: real densities that are continuous and nonnegative
  on an open set, and present the same measure there, are equal there.
-/

public section

open scoped ENNReal

namespace MeasureTheory

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {ν : Measure X} [SigmaFinite ν] [ν.IsOpenPosMeasure] {U : Set X}

/-- **Continuous densities on an open set are unique.** Two densities with values in `ℝ≥0∞`,
continuous on an open set `U`, present the same measure on `U` if and only if they are equal on
`U`, for a σ-finite reference measure that is positive on nonempty open sets. -/
theorem withDensity_restrict_eq_iff_eqOn (hU : IsOpen U) {f g : X → ℝ≥0∞}
    (hf : ContinuousOn f U) (hg : ContinuousOn g U) :
    (ν.restrict U).withDensity f = (ν.restrict U).withDensity g ↔ Set.EqOn f g U := by
  rw [withDensity_eq_iff_of_sigmaFinite (hf.aemeasurable hU.measurableSet)
    (hg.aemeasurable hU.measurableSet)]
  exact ⟨fun h ↦ Measure.eqOn_open_of_ae_eq h hU hf hg,
    fun h ↦ h.aeEq_restrict hU.measurableSet⟩

/-- Two real densities, continuous and nonnegative on an open set `U`, that present the same
measure on `U` are equal on `U`, for a σ-finite reference measure that is positive on nonempty open
sets. -/
theorem eqOn_of_withDensity_ofReal_eq (hU : IsOpen U) {p q : X → ℝ} (hp : ContinuousOn p U)
    (hq : ContinuousOn q U) (hp0 : ∀ x ∈ U, 0 ≤ p x) (hq0 : ∀ x ∈ U, 0 ≤ q x)
    (h : (ν.restrict U).withDensity (fun x ↦ ENNReal.ofReal (p x)) =
      (ν.restrict U).withDensity (fun x ↦ ENNReal.ofReal (q x))) :
    Set.EqOn p q U := fun x hx ↦
  (ENNReal.ofReal_eq_ofReal_iff (hp0 x hx) (hq0 x hx)).1 <|
    (withDensity_restrict_eq_iff_eqOn hU (ENNReal.continuous_ofReal.comp_continuousOn hp)
      (ENNReal.continuous_ofReal.comp_continuousOn hq)).1 h hx

end MeasureTheory
