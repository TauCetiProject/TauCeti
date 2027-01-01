/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.InnerProductSpace.Euclidean.Box

/-!
# Volume on open boxes

Under the coordinate identification, volume on an open Euclidean box is the product
of the restrictions of Lebesgue measure to its coordinate intervals.
-/

public section

open MeasureTheory Set

namespace TauCeti.PDE

variable {ι : Type*} [Fintype ι]

/-- The identification `ι → ℝ ≃ EuclideanSpace ℝ ι` carries the product of the intervals
`(aᵢ, bᵢ)` onto the box, preserving volume. -/
theorem measurePreserving_toLp_boxDomain (a b : ι → ℝ) :
    MeasurePreserving (MeasurableEquiv.toLp 2 (ι → ℝ))
      (Measure.pi fun i ↦ volume.restrict (Ioo (a i) (b i)))
      (volume.restrict (boxDomain a b : Set (EuclideanSpace ℝ ι))) := by
  have hpre : MeasurableEquiv.toLp 2 (ι → ℝ) ⁻¹' (boxDomain a b : Set (EuclideanSpace ℝ ι)) =
      univ.pi fun i => Ioo (a i) (b i) := by
    ext y
    simp
  rw [← Measure.restrict_pi_pi, ← volume_pi, ← hpre, MeasurableEquiv.coe_toLp]
  exact (PiLp.volume_preserving_toLp ι).restrict_preimage (boxDomain a b).isOpen.measurableSet

end TauCeti.PDE
