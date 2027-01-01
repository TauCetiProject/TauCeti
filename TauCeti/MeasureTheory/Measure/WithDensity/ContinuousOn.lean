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
a measure on a manifold in two overlapping charts. For densities continuous on the whole space see
`MeasureTheory.withDensity_eq_iff_of_continuous` and
`MeasureTheory.continuous_eq_of_withDensity_ofReal_eq`.

## Main results

* `MeasureTheory.eqOn_of_withDensity_ofReal_eq`: real densities that are continuous and nonnegative
  on an open set, and present the same measure there, are equal there.
-/

public section

namespace MeasureTheory

/-- **Continuous densities on an open set are unique.** Two real densities, continuous and
nonnegative on an open set `U`, that present the same measure on `U` are equal on `U`, for a
σ-finite reference measure that is positive on nonempty open sets. -/
theorem eqOn_of_withDensity_ofReal_eq {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {ν : Measure X} [SigmaFinite ν] [ν.IsOpenPosMeasure] {U : Set X}
    (hU : IsOpen U) {p q : X → ℝ} (hp : ContinuousOn p U) (hq : ContinuousOn q U)
    (hp0 : ∀ x ∈ U, 0 ≤ p x) (hq0 : ∀ x ∈ U, 0 ≤ q x)
    (h : (ν.restrict U).withDensity (fun x ↦ ENNReal.ofReal (p x)) =
      (ν.restrict U).withDensity (fun x ↦ ENNReal.ofReal (q x))) :
    Set.EqOn p q U := fun x hx ↦ by
  have hp' := ENNReal.continuous_ofReal.comp_continuousOn hp
  have hq' := ENNReal.continuous_ofReal.comp_continuousOn hq
  exact (ENNReal.ofReal_eq_ofReal_iff (hp0 x hx) (hq0 x hx)).1 <| Measure.eqOn_open_of_ae_eq
    ((withDensity_eq_iff_of_sigmaFinite (hp'.aemeasurable hU.measurableSet)
      (hq'.aemeasurable hU.measurableSet)).1 h) hU hp' hq' hx

end MeasureTheory
