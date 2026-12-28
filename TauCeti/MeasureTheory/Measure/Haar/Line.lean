/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Normed.Module.FiniteDimension

/-!
# Additive Haar measure along the lines in a given direction

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ` and let
`v ≠ 0` be a vector of `E`. In linear coordinates `E ≃ E' × ℝ` in which `v` is the last basis
vector, `μ` is the product of an additive Haar measure on `E'` and Lebesgue measure on the lines
`t ↦ x + t • v` (`TauCeti.exists_measurePreserving_add_smul`). With Tonelli's theorem, an estimate
for functions of one real variable can then be integrated over all lines parallel to `v`.

In an inner product space with its volume measure and for a unit vector `v`, the orthogonal
complement of `v` is a canonical choice of `E'`
(`TauCeti.measurePreserving_orthogonalLineEquiv`).
-/

public section

open MeasureTheory Measure

namespace TauCeti

/-- **Haar measure along lines.** Let `v ≠ 0` be a vector of a finite-dimensional real normed space
`E` and let `E'` have one dimension less. Then an additive Haar measure `μ` on `E` is the image of
the product of an additive Haar measure `ν` on `E'` and Lebesgue measure on `ℝ` under
`(y, t) ↦ ι y + t • v`, for a linear map `ι : E' → E`. -/
theorem exists_measurePreserving_add_smul {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E']
    (μ : Measure E) [μ.IsAddHaarMeasure] (hE : Module.finrank ℝ E' + 1 = Module.finrank ℝ E)
    {v : E} (hv : v ≠ 0) :
    ∃ (ι : E' →L[ℝ] E) (ν : Measure E'), ν.IsAddHaarMeasure ∧
      MeasurePreserving (fun p : E' × ℝ ↦ ι p.1 + p.2 • v) (ν.prod volume) μ := by
  obtain ⟨L, hL⟩ := exists_continuousLinearEquiv_prod_apply_eq hE hv
  have hμ : (μ.map L).IsAddHaarMeasure := L.isAddHaarMeasure_map μ
  set c := addHaarScalarFactor (μ.map L) ((addHaar : Measure E').prod volume)
  have hc : c ≠ 0 := (addHaarScalarFactor_pos_of_isAddHaarMeasure _ _).ne'
  refine ⟨(L.symm : E' × ℝ →L[ℝ] E).comp (.inl ℝ E' ℝ), c • addHaar,
    IsAddHaarMeasure.nnreal_smul _ hc, ?_⟩
  have hprod : ((c • addHaar : Measure E').prod volume) = μ.map L := by
    rw [isAddLeftInvariant_eq_smul (μ.map L) ((addHaar : Measure E').prod volume)]
    exact prod_smul_left c
  have hfun : (fun p : E' × ℝ ↦ (L.symm : E' × ℝ →L[ℝ] E).comp (.inl ℝ E' ℝ) p.1 + p.2 • v) =
      L.symm := by
    funext p
    rw [← L.symm_apply_apply v, hL, ← map_smul]
    simp [← map_add]
  rw [hprod, hfun]
  exact ⟨L.symm.continuous.measurable, by
    rw [Measure.map_map L.symm.continuous.measurable L.continuous.measurable]
    simp⟩

end TauCeti
