/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UnitDisc.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import TauCeti.MeasureTheory.Function.Coarea.Eilenberg

/-!
# Slices in the unit disc of a set of locally finite Hausdorff measure

Let `S ⊆ P × ℂ`, with `P` a finite-dimensional real normed space, have finite `(dim P)`-dimensional
Hausdorff measure near each of its points `(w, z)` with `‖z‖ < 1`. By Eilenberg's inequality almost
every slice of `S` in the open unit disc is discrete, hence finite when it is compact.

## Main results

* `MeasureTheory.Measure.ae_finite_setOf_unitDisc_of_isCompact`: almost every slice of `S` in the
  unit disc that is compact is finite.
-/

public section

open MeasureTheory Metric Set Module
open Complex.UnitDisc
open scoped Complex.UnitDisc Topology

/-- **Almost every compact slice in the unit disc is finite.** Let `P` be a finite-dimensional real
normed space with an additive Haar measure `ν`, and let every point `(w, z)` of `S ⊆ P × ℂ` with
`‖z‖ < 1` have a neighborhood `U` with `μH[dim P] (S ∩ U) < ∞`. Then for `ν`-almost every `w` the
slice `{z ∈ 𝔻 | (w, z) ∈ S}` is finite if it is compact. -/
theorem MeasureTheory.Measure.ae_finite_setOf_unitDisc_of_isCompact {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [MeasurableSpace P]
    [BorelSpace P] (ν : Measure P) [ν.IsAddHaarMeasure] {S : Set (P × ℂ)}
    (hS : ∀ p ∈ S, ‖p.2‖ < 1 → ∃ U ∈ 𝓝 p, μH[finrank ℝ P] (S ∩ U) ≠ ⊤) :
    ∀ᵐ w ∂ν, IsCompact {z : 𝔻 | (w, (z : ℂ)) ∈ S} → {z : 𝔻 | (w, (z : ℂ)) ∈ S}.Finite := by
  set T := S ∩ {p : P × ℂ | ‖p.2‖ < 1}
  have hT : ∀ p ∈ T, ∃ U ∈ 𝓝 p, μH[finrank ℝ P] (T ∩ U) ≠ ⊤ := fun p hp ↦
    let ⟨U, hU, hUS⟩ := hS p hp.1 hp.2
    ⟨U, hU, ne_top_of_le_ne_top hUS (measure_mono (inter_subset_inter_left _ inter_subset_left))⟩
  filter_upwards [TauCeti.ae_isDiscrete_preimage_prodMk ν hT] with w hw h
  -- The image of the slice in `ℂ` is a compact subset of the discrete slice of `T` over `w`.
  have hsub : ((↑) : 𝔻 → ℂ) '' {z : 𝔻 | (w, (z : ℂ)) ∈ S} ⊆ Prod.mk w ⁻¹' T := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨hz, z.norm_lt_one⟩
  exact (((h.image continuous_coe).finite (hw.mono hsub)).preimage coe_injective.injOn).subset
    (subset_preimage_image _ _)
