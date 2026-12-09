/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.BandChart

/-!
# Changing the domain of a conformal band chart

A conformal band chart `Φ` of a domain `U ⊆ ℝ × ℝ` (`TauCeti.ConformalBandChart`) asks of `U` only
that almost every point of the plane lies in it. So `Φ` is a conformal band chart of every domain
`U'` of full measure, with the same chart, conformal scale, band coordinates and center
(`TauCeti.ConformalBandChart.ofAEMem`). An end of one punctured domain that is also an end of
another, such as the output end of the pair of pants seen as the output end of a sphere with moving
input ends, carries this band chart on both. The jet coefficient of the transfer does not see the
domain (`TauCeti.ConformalBandChart.transferCoeff_ofAEMem`).

For a weight `ρ` that is continuous on an open domain `U`, and a continuous cutoff `β` vanishing
near every point outside `U` other than the center of the chart, the function `√ρ β` read along
the chart is continuous (`TauCeti.ConformalBandChart.continuous_sqrt_chart_mul`), as the
continuity of the jet coefficient of the transfer
(`TauCeti.ConformalBandChart.continuous_transferCoeff`) requires.

## Main definitions

* `TauCeti.ConformalBandChart.ofAEMem`: a conformal band chart of `U`, as one of a domain `U'` of
  full measure.
-/

public section

noncomputable section

open Set Function MeasureTheory

namespace TauCeti

namespace ConformalBandChart

variable {U U' : Set (ℝ × ℝ)} (Φ : ConformalBandChart U)

/-- **A conformal band chart of a domain of full measure.** The chart, conformal scale, band
coordinates and center of a conformal band chart of `U` form one of every domain `U'` that contains
almost every point of the plane. -/
def ofAEMem (h : ∀ᵐ z, z ∈ U') : ConformalBandChart U' :=
  { Φ with ae_mem := h }

@[simp]
theorem ofAEMem_chart (h : ∀ᵐ z, z ∈ U') : (Φ.ofAEMem h).chart = Φ.chart :=
  (rfl)

@[simp]
theorem ofAEMem_scale (h : ∀ᵐ z, z ∈ U') : (Φ.ofAEMem h).scale = Φ.scale :=
  (rfl)

@[simp]
theorem ofAEMem_bandCoord (h : ∀ᵐ z, z ∈ U') : (Φ.ofAEMem h).bandCoord = Φ.bandCoord :=
  (rfl)

@[simp]
theorem ofAEMem_center (h : ∀ᵐ z, z ∈ U') : (Φ.ofAEMem h).center = Φ.center :=
  (rfl)

/-- The jet coefficient of the transfer along a band chart does not depend on its domain. -/
@[simp]
theorem transferCoeff_ofAEMem {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (h : ∀ᵐ z, z ∈ U') (ρ β : ℝ × ℝ → ℝ) :
    (Φ.ofAEMem h).transferCoeff (V := V) ρ β = Φ.transferCoeff (V := V) ρ β := by
  funext ζ
  refine ContinuousLinearMap.ext fun x ↦ ?_
  simp only [transferCoeff_apply, ofAEMem_chart, ofAEMem_scale]

/-- **The weighted cutoff read along a band chart is continuous.** For a weight `ρ` on `U` and a
continuous cutoff `β` vanishing near every point outside `U` other than the center of the chart,
`√ρ β` read along the chart is continuous. -/
theorem continuous_sqrt_chart_mul {ρ : ℝ × ℝ → ℝ} (hρ : ConformalSobolev.IsWeight U ρ)
    {β : ℝ × ℝ → ℝ} (hβ : Continuous β) (hβU : ∀ z ∈ tsupport β, z ≠ Φ.center → z ∈ U) :
    Continuous fun ζ ↦ √(ρ (Φ.chart ζ)) * β (Φ.chart ζ) := by
  refine continuous_iff_continuousAt.2 fun ζ ↦
    ContinuousAt.comp (g := fun w ↦ √(ρ w) * β w) ?_ Φ.continuous_chart.continuousAt
  by_cases hw : Φ.chart ζ ∈ U
  · exact (Real.continuous_sqrt.continuousAt.comp
      (hρ.continuousOn.continuousAt (hρ.isOpen.mem_nhds hw))).mul hβ.continuousAt
  · -- Off `U` the cutoff vanishes near the point, and so does `√ρ β`.
    have hβw : Φ.chart ζ ∉ tsupport β := fun h ↦ hw (hβU _ h (Φ.chart_ne_center ζ))
    refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hβw] with y hy
    simp [hy]

end ConformalBandChart

end TauCeti
