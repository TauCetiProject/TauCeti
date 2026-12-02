/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Measure.SmoothDensity
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-!
# Two smooth positive densities differ by a smooth positive weight

On a second countable manifold modelled on a finite-dimensional real normed space `E`, any two
measures `μ`, `μ'` with smooth positive densities (`TauCeti.HasSmoothPositiveDensity`) that are
finite on compact sets differ by a smooth positive weight: `μ' = ρ μ` with `ρ` smooth and positive
(`TauCeti.HasSmoothPositiveDensity.exists_eq_withDensity`). This is the smooth counterpart of the
comparison of positive continuous density measures
(`TauCeti.IsPositiveDensityMeasure.exists_eq_withDensity`), which supplies a continuous weight.

In a chart `e` of the maximal atlas the two measures read as `w(y) dy` and `w'(y) dy`, with `w`,
`w'` smooth and positive on the chart target, while `ρ μ` reads as `ρ(e⁻¹ y) w(y) dy`. Two
continuous densities of the same measure on an open set agree everywhere there, so
`ρ ∘ e⁻¹ = w' / w` on the chart target, and `ρ` is smooth.

Weighting by such a `ρ` is how a smooth positive density is compared with a reference one, for
instance with the Riemannian volume of an auxiliary metric, so that results proved for the
reference density, such as the existence of formal transposes, carry over.

## Main results

* `TauCeti.HasSmoothPositiveDensity.exists_eq_withDensity`: two measures with smooth positive
  densities that are finite on compact sets differ by a smooth positive weight.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218 (2013), Chapter 16,
  the section on densities.
-/

public section

open Set MeasureTheory
open scoped ContDiff Manifold ENNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  {μ μ' : Measure M} [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts μ']

/-- **Comparison of smooth densities.** On a second countable manifold, two measures with smooth
positive densities that are finite on compact sets differ by a smooth positive weight:
`μ' = ρ μ`. -/
theorem HasSmoothPositiveDensity.exists_eq_withDensity (hμ : HasSmoothPositiveDensity E μ)
    (hμ' : HasSmoothPositiveDensity E μ') :
    ∃ ρ : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ ρ ∧ (∀ x, 0 < ρ x) ∧
      μ' = μ.withDensity fun x ↦ ENNReal.ofReal (ρ x) := by
  obtain ⟨ρ, hρc, hρpos, rfl⟩ :=
    hμ.isPositiveDensityMeasure.exists_eq_withDensity hμ'.isPositiveDensityMeasure
  refine ⟨ρ, fun x ↦ ?_, hρpos, rfl⟩
  let e := chartAt E x
  have he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M := IsManifold.chart_mem_maximalAtlas x
  have hsrc : MeasurableSet e.source := e.open_source.measurableSet
  obtain ⟨w, hw, hwpos, hwμ⟩ := hμ.exists_map_restrict_source_eq_withDensity he
  obtain ⟨w', hw', hw'pos, hwμ'⟩ := hμ'.exists_map_restrict_source_eq_withDensity he
  -- Read in the chart, `ρ μ` has density `(ρ ∘ e⁻¹) w`.
  have hh : ContinuousOn (fun y ↦ ρ (e.symm y)) e.target :=
    hρc.comp_continuousOn e.continuousOn_symm
  have hmap := map_withDensity_restrict_extChartAt_source (I := 𝓘(ℝ, E)) (x := x)
    (μ := μ) (ν := volume) (w := w) (h := fun y ↦ ρ (e.symm y)) (by simpa using hw.continuousOn)
    (by simpa using hh) (by simpa using fun y _ ↦ (hρpos (e.symm y)).le) (by simpa using hwμ)
  simp only [extChartAt_source, extChartAt_target, extChartAt_coe, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, range_id, preimage_id_eq, id_eq, inter_univ,
    Function.id_comp] at hmap
  have hcongr : ((μ.restrict e.source).withDensity fun z ↦ ENNReal.ofReal (ρ (e.symm (e z)))) =
      (μ.restrict e.source).withDensity fun z ↦ ENNReal.ofReal (ρ z) :=
    withDensity_congr_ae <| (ae_restrict_mem hsrc).mono fun z hz ↦ by simp only [e.left_inv hz]
  rw [hcongr, ← restrict_withDensity hsrc, hwμ'] at hmap
  -- Two continuous densities of the same measure agree on the open chart target.
  have hc (f : E → ℝ) (hf : ContinuousOn f e.target) :
      ContinuousOn (fun y ↦ ENNReal.ofReal (f y)) e.target :=
    ENNReal.continuous_ofReal.comp_continuousOn hf
  have hcw : ContinuousOn (fun y ↦ ρ (e.symm y) * w y) e.target := hh.mul hw.continuousOn
  have hae := (withDensity_eq_iff_of_sigmaFinite
    ((hc _ hw'.continuousOn).aemeasurable e.open_target.measurableSet)
    ((hc _ hcw).aemeasurable e.open_target.measurableSet)).1 hmap
  have heq : EqOn (fun y ↦ ρ (e.symm y)) (fun y ↦ w' y / w y) e.target := fun y hy ↦ by
    have h := Measure.eqOn_open_of_ae_eq (by simpa using hae) e.open_target
      (hc _ hw'.continuousOn) (hc _ hcw) hy
    rw [ENNReal.ofReal_eq_ofReal_iff (hw'pos y hy).le (mul_pos (hρpos _) (hwpos y hy)).le] at h
    simp only [h, mul_div_cancel_right₀ _ (hwpos y hy).ne']
  -- Hence `ρ = (w' / w) ∘ e` is smooth on the chart source.
  have hsm : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun z ↦ w' (e z) / w (e z)) e.source :=
    ((hw'.div hw fun y hy ↦ (hwpos y hy).ne').contMDiffOn.comp
      (contMDiffOn_of_mem_maximalAtlas he) fun z hz ↦ e.map_source hz)
  refine (hsm.congr fun z hz ↦ ?_).contMDiffAt (e.open_source.mem_nhds (mem_chart_source E x))
  have h := heq (e.map_source hz)
  simp only [e.left_inv hz] at h
  exact h

end TauCeti
