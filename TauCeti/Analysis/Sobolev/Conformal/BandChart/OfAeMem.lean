/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.BandChart

/-!
# A conformal band chart of another domain of full measure

A conformal band chart `Φ` of a domain `U ⊆ ℝ × ℝ` (`TauCeti.ConformalBandChart`) asks of its
domain only that it has full measure. So the chart, conformal scale, band coordinates and center of
`Φ` form a conformal band chart of every other domain `U'` of full measure
(`TauCeti.ConformalBandChart.ofAeMem`). This moves the band chart of an end of one punctured
domain to a domain with more punctures, such as the end charts of the pair of pants read on a
sphere with moving input ends.

## Main definitions

* `TauCeti.ConformalBandChart.ofAeMem`: a conformal band chart read as a band chart of another
  domain of full measure.
-/

public section

noncomputable section

open MeasureTheory

namespace TauCeti

namespace ConformalBandChart

variable {U U' : Set (ℝ × ℝ)} (Φ : ConformalBandChart U)

/-- **A conformal band chart of another domain of full measure.** The chart, conformal scale, band
coordinates and center of a conformal band chart of `U` form a conformal band chart of every
domain `U'` that contains almost every point of the plane. -/
def ofAeMem (h : ∀ᵐ z, z ∈ U') : ConformalBandChart U' :=
  { Φ with ae_mem := h }

/-- The chart is unchanged. -/
@[simp]
theorem ofAeMem_chart (h : ∀ᵐ z, z ∈ U') : (Φ.ofAeMem h).chart = Φ.chart :=
  (rfl)

/-- The conformal scale is unchanged. -/
@[simp]
theorem ofAeMem_scale (h : ∀ᵐ z, z ∈ U') : (Φ.ofAeMem h).scale = Φ.scale :=
  (rfl)

/-- The band coordinates are unchanged. -/
@[simp]
theorem ofAeMem_bandCoord (h : ∀ᵐ z, z ∈ U') : (Φ.ofAeMem h).bandCoord = Φ.bandCoord :=
  (rfl)

/-- The center is unchanged. -/
@[simp]
theorem ofAeMem_center (h : ∀ᵐ z, z ∈ U') : (Φ.ofAeMem h).center = Φ.center :=
  (rfl)

end ConformalBandChart

end TauCeti
