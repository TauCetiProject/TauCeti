/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Lebesgue integrals over shrinking sublevel sets

The integral of a function `h : α → ℝ≥0∞` with finite integral over the sublevel set `{u ≤ m}` of a
real function `u` is right-continuous in `m`: it tends to the integral over `{u ≤ c}` as `m`
decreases to `c`. In particular it tends to zero if `u > c` almost everywhere.

## Main statements

* `TauCeti.tendsto_setLIntegral_sublevel_nhdsGT`: `∫⁻_{u ≤ m} h → ∫⁻_{u ≤ c} h` as `m ↓ c`.
* `TauCeti.tendsto_setLIntegral_sublevel_nhdsGT_zero`: the limit is zero if `c < u` almost
  everywhere.
-/

public section

namespace TauCeti

open MeasureTheory Filter Set
open scoped ENNReal Topology

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {h : α → ℝ≥0∞} {u : α → ℝ} {c : ℝ}

/-- The integrals of a function with finite integral over the sublevel sets `{u ≤ m}` tend to its
integral over `{u ≤ c}` as `m` decreases to `c`. -/
theorem tendsto_setLIntegral_sublevel_nhdsGT (hh : ∫⁻ x, h x ∂μ ≠ ⊤) (hu : AEMeasurable u μ) :
    Tendsto (fun m : ℝ ↦ ∫⁻ x in {x | u x ≤ m}, h x ∂μ) (𝓝[>] c)
      (𝓝 (∫⁻ x in {x | u x ≤ c}, h x ∂μ)) := by
  have hν : IsFiniteMeasure (μ.withDensity h) := isFiniteMeasure_withDensity hh
  have hmeas (m : ℝ) : NullMeasurableSet {x | u x ≤ m} μ :=
    nullMeasurableSet_le hu aemeasurable_const
  have hInter : (⋂ m > c, {x | u x ≤ m}) = {x | u x ≤ c} := by
    ext x
    simp only [mem_iInter, mem_ofPred_eq]
    exact ⟨le_of_forall_gt_imp_ge_of_dense, fun hx m hm ↦ hx.trans hm.le⟩
  have hlim := tendsto_measure_biInter_gt (μ := μ.withDensity h) (s := fun m ↦ {x | u x ≤ m})
    (a := c) (fun m _ ↦ (hmeas m).mono_ac (withDensity_absolutelyContinuous μ h))
    (fun i j _ hij x (hx : u x ≤ i) ↦ hx.trans hij) ⟨c + 1, lt_add_one c, measure_ne_top _ _⟩
  rw [hInter, withDensity_apply₀ h (hmeas c)] at hlim
  exact hlim.congr fun m ↦ withDensity_apply₀ h (hmeas m)

/-- The integrals of a function with finite integral over the sublevel sets `{u ≤ m}` tend to zero
as `m` decreases to `c`, if `u > c` almost everywhere. -/
theorem tendsto_setLIntegral_sublevel_nhdsGT_zero (hh : ∫⁻ x, h x ∂μ ≠ ⊤) (hu : AEMeasurable u μ)
    (hc : ∀ᵐ x ∂μ, c < u x) :
    Tendsto (fun m : ℝ ↦ ∫⁻ x in {x | u x ≤ m}, h x ∂μ) (𝓝[>] c) (𝓝 0) := by
  have h0 : ∫⁻ x in {x | u x ≤ c}, h x ∂μ = 0 :=
    setLIntegral_measure_zero _ _ (by simpa [ae_iff] using hc)
  exact h0 ▸ tendsto_setLIntegral_sublevel_nhdsGT hh hu

end TauCeti
