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
domain (`TauCeti.ConformalBandChart.transferCoeff_ofAEMem`). The plane with finitely many points of
`ℂ` removed is such a domain (`TauCeti.ae_forall_equivRealProdCLM_symm_ne`).

## Main definitions

* `TauCeti.ConformalBandChart.ofAEMem`: a conformal band chart of `U`, as one of a domain `U'` of
  full measure.
-/

public section

noncomputable section

open Set Function MeasureTheory

namespace TauCeti

/-- Almost every point of the plane `ℝ × ℝ`, read in `ℂ`, avoids finitely many given points. -/
theorem ae_forall_equivRealProdCLM_symm_ne {ι : Type*} [Finite ι] (c : ι → ℂ) :
    ∀ᵐ z : ℝ × ℝ, ∀ i, Complex.equivRealProdCLM.symm z ≠ c i := by
  refine measure_mono_null (t := range fun i ↦ Complex.equivRealProdCLM (c i))
    (fun z hz ↦ ?_) ?_
  · obtain ⟨i, hi⟩ : ∃ i, Complex.equivRealProdCLM.symm z = c i := by
      by_contra h
      exact hz fun i hi ↦ h ⟨i, hi⟩
    exact ⟨i, show Complex.equivRealProdCLM (c i) = z by
      rw [← hi, ContinuousLinearEquiv.apply_symm_apply]⟩
  · rw [Measure.volume_eq_prod]
    exact (finite_range _).measure_zero _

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

end ConformalBandChart

end TauCeti
