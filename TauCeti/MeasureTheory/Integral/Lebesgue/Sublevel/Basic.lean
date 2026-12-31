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
# Sublevel sets and Lebesgue integrals

The integral of a function `h : α → ℝ≥0∞` over the sublevel set `{u ≤ m}` of a function `u` with
values in a densely ordered space is right-continuous in `m`: if some integral over `{u ≤ m}` with
`m > c` is finite, it tends to the integral over `{u ≤ c}` as `m` decreases to `c`. In particular it
tends to zero if `u > c` almost everywhere.

If `u ≥ c` almost everywhere, the sublevel sets `{u < y}` with `y ≤ c` are null, so that an integral
of their measures over all levels `y`, against any weight, is the integral over the levels `y > c`.

## Main statements

* `MeasureTheory.Measure.setLIntegral_Ioi_mul_measure_lt`: if `c ≤ u` almost everywhere, only the
  levels `y > c` contribute to `∫⁻ w y * μ {u < y}`.
* `TauCeti.tendsto_setLIntegral_sublevel_nhdsGT`: `∫⁻_{u ≤ m} h → ∫⁻_{u ≤ c} h` as `m ↓ c`.
* `TauCeti.tendsto_setLIntegral_sublevel_nhdsGT_of_ae_lt`: the limit is zero if `c < u` almost
  everywhere.
-/

public section

namespace MeasureTheory.Measure

open Set
open scoped ENNReal

/-- If `c ≤ u` almost everywhere, the levels `y ≤ c` do not contribute to an integral of the
measures `μ {u < y}` of the sublevel sets against a weight `w`. Neither `u` nor `w` need be
measurable. -/
theorem setLIntegral_Ioi_mul_measure_lt {α β : Type*} [MeasurableSpace α] [Preorder β]
    [MeasurableSpace β] (μ : Measure α) {ν : Measure β} {u : α → β} {c : β}
    (hu : ∀ᵐ x ∂μ, c ≤ u x) (w : β → ℝ≥0∞) :
    ∫⁻ y in Ioi c, w y * μ {x | u x < y} ∂ν = ∫⁻ y, w y * μ {x | u x < y} ∂ν := by
  refine setLIntegral_eq_of_support_subset fun y hy ↦ ?_
  by_contra hyc
  have hnull : μ {x | u x < y} = 0 := measure_eq_zero_iff_ae_notMem.2 <|
    hu.mono fun _ hx hxy ↦ hyc (hx.trans_lt hxy)
  simp [hnull] at hy

end MeasureTheory.Measure

namespace TauCeti

open MeasureTheory Filter Set
open scoped ENNReal Topology

variable {α β : Type*} [MeasurableSpace α] {μ : Measure α} [LinearOrder β] [DenselyOrdered β]
  [TopologicalSpace β] [OrderTopology β] [FirstCountableTopology β] [MeasurableSpace β]
  [OpensMeasurableSpace β] {h : α → ℝ≥0∞} {u : α → β} {c : β}

/-- The integrals of a function over the sublevel sets `{u ≤ m}` tend to its integral over `{u ≤ c}`
as `m` decreases to `c`, if one of them is finite for some `m > c`. -/
theorem tendsto_setLIntegral_sublevel_nhdsGT (hh : ∃ m > c, ∫⁻ x in {x | u x ≤ m}, h x ∂μ ≠ ⊤)
    (hu : AEMeasurable u μ) :
    Tendsto (fun m ↦ ∫⁻ x in {x | u x ≤ m}, h x ∂μ) (𝓝[>] c)
      (𝓝 (∫⁻ x in {x | u x ≤ c}, h x ∂μ)) := by
  have hmeas (m : β) : NullMeasurableSet {x | u x ≤ m} μ :=
    hu.nullMeasurable measurableSet_Iic
  have hInter : (⋂ m > c, {x | u x ≤ m}) = {x | u x ≤ c} := by
    ext x
    simp only [mem_iInter, mem_ofPred_eq]
    exact ⟨le_of_forall_gt_imp_ge_of_dense, fun hx m hm ↦ hx.trans hm.le⟩
  have hlim := tendsto_measure_biInter_gt (μ := μ.withDensity h) (s := fun m ↦ {x | u x ≤ m})
    (a := c) (fun m _ ↦ (hmeas m).mono_ac (withDensity_absolutelyContinuous μ h))
    (fun i j _ hij x (hx : u x ≤ i) ↦ hx.trans hij)
    (by simpa only [withDensity_apply₀ h (hmeas _)] using hh)
  rw [hInter, withDensity_apply₀ h (hmeas c)] at hlim
  exact hlim.congr fun m ↦ withDensity_apply₀ h (hmeas m)

/-- The integrals of a function over the sublevel sets `{u ≤ m}` tend to zero as `m` decreases to
`c`, if one of them is finite for some `m > c`, and `u > c` almost everywhere. -/
theorem tendsto_setLIntegral_sublevel_nhdsGT_of_ae_lt
    (hh : ∃ m > c, ∫⁻ x in {x | u x ≤ m}, h x ∂μ ≠ ⊤) (hu : AEMeasurable u μ)
    (hc : ∀ᵐ x ∂μ, c < u x) :
    Tendsto (fun m ↦ ∫⁻ x in {x | u x ≤ m}, h x ∂μ) (𝓝[>] c) (𝓝 0) := by
  have h0 : ∫⁻ x in {x | u x ≤ c}, h x ∂μ = 0 :=
    setLIntegral_measure_zero _ _ (by simpa [ae_iff] using hc)
  exact h0 ▸ tendsto_setLIntegral_sublevel_nhdsGT hh hu

end TauCeti
