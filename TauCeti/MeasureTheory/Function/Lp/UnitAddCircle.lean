/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import TauCeti.MeasureTheory.Measure.AddCircle

/-!
# `Lᵖ` of the unit circle as `Lᵖ` of the interval `[0, 1]`

The covering map `ℝ → ℝ / ℤ`, restricted to the fundamental domain `[0, 1]`, carries Lebesgue
measure to the Haar probability measure, and reading a point of the circle in `(0, 1]` inverts it
(`TauCeti.UnitAddCircle.measurePreserving_coe_Icc`,
`TauCeti.UnitAddCircle.measurePreserving_equivIoc`). Precomposition with these two maps therefore
identifies `Lᵖ([0, 1], E)` with `Lᵖ(ℝ / ℤ, E)` for the Haar probability measure, the measure for
which Mathlib defines Fourier coefficients. Through this identification the Fourier coefficients
of a function on `[0, 1]` are the integrals `∫₀¹ e^{-2πint} g(t) dt`.

## Main definitions

* `TauCeti.UnitAddCircle.intervalLpₗᵢ 𝕜`: the linear isometric equivalence
  `Lᵖ([0, 1], E) ≃ₗᵢ[𝕜] Lᵖ(ℝ / ℤ, E)`.

## Main statements

* `TauCeti.UnitAddCircle.ae_intervalLpₗᵢ_coe`: the image of `g` takes the value `g t` at the point
  of the circle represented by almost every `t ∈ [0, 1]`.
* `TauCeti.UnitAddCircle.fourierCoeff_intervalLpₗᵢ`: the `n`-th Fourier coefficient of the image of
  `g` is `∫₀¹ e^{-2πint} g(t) dt`.
* `MeasureTheory.MemLp.exists_periodic_continuous_eLpNorm_sub_le`: continuous functions of period
  one are dense in `Lᵖ([0, 1), E)` for finite `p`.
* `MeasureTheory.MemLp.indicator_Ioo_comp_coe`: cutting off the periodic lift of an `Lᵖ` function
  on the unit circle to any bounded open interval `(a, b)` lies in `Lᵖ(ℝ; E)`.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace TauCeti.UnitAddCircle

variable {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞} [Fact (1 ≤ p)]
variable (𝕜 : Type*) [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]

/-- **`Lᵖ` of the unit circle is `Lᵖ` of `[0, 1]`.** The linear isometric equivalence
`Lᵖ([0, 1], E) ≃ Lᵖ(ℝ / ℤ, E)`, for the Haar probability measure on the circle, inverse to
precomposition with the covering map. -/
def intervalLpₗᵢ :
    Lp E p (volume.restrict (Icc (0 : ℝ) 1)) ≃ₗᵢ[𝕜]
      Lp E p (AddCircle.haarAddCircle : Measure UnitAddCircle) :=
  (Lp.compMeasurePreservingₗᵢEquiv 𝕜 measurePreserving_coe_Icc measurePreserving_equivIoc
    (Eventually.of_forall fun _ ↦ AddCircle.coe_equivIoc)).symm

/-- The image of `g ∈ Lᵖ([0, 1], E)` in `Lᵖ(ℝ / ℤ, E)` takes the value `g t` at the point of the
circle represented by almost every `t ∈ [0, 1]`. -/
theorem ae_intervalLpₗᵢ_coe (g : Lp E p (volume.restrict (Icc (0 : ℝ) 1))) :
    ∀ᵐ t : ℝ ∂(volume.restrict (Icc (0 : ℝ) 1)),
      intervalLpₗᵢ 𝕜 g (t : UnitAddCircle) = g t := by
  have h := Lp.coeFn_compMeasurePreservingₗᵢEquiv 𝕜 measurePreserving_coe_Icc
    measurePreserving_equivIoc (Eventually.of_forall fun _ ↦ AddCircle.coe_equivIoc)
    (intervalLpₗᵢ 𝕜 g)
  rw [intervalLpₗᵢ, LinearIsometryEquiv.apply_symm_apply] at h
  filter_upwards [h] with t ht
  exact ht.symm

/-- The `n`-th Fourier coefficient of the image of `g ∈ Lᵖ([0, 1], E)` in `Lᵖ(ℝ / ℤ, E)` is
`∫₀¹ e^{-2πint} g(t) dt`. -/
theorem fourierCoeff_intervalLpₗᵢ [NormedSpace ℂ E] (g : Lp E p (volume.restrict (Icc (0 : ℝ) 1)))
    (n : ℤ) :
    AddCircle.fourierCoeff (intervalLpₗᵢ 𝕜 g) n =
      ∫ t in (0 : ℝ)..1, AddCircle.fourier (-n) (t : UnitAddCircle) • g t := by
  rw [AddCircle.fourierCoeff_eq_intervalIntegral _ n 0, zero_add, div_one, one_smul]
  refine intervalIntegral.integral_congr_ae_restrict ?_
  rw [uIoc_of_le zero_le_one]
  filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self
    (ae_intervalLpₗᵢ_coe 𝕜 g)] with t ht
  rw [ht]

end TauCeti.UnitAddCircle

namespace MeasureTheory.MemLp

open Function

/-- Pulling back `f ∈ Lᵖ(ℝ / ℤ; E)` along the covering map and cutting off to any bounded open
interval `(a, b)` gives a function in `Lᵖ(ℝ; E)`. -/
theorem indicator_Ioo_comp_coe {E : Type*} [TopologicalSpace E] [ESeminormedAddMonoid E]
    {p : ℝ≥0∞} {f : UnitAddCircle → E} (hf : MemLp f p AddCircle.haarAddCircle) (a b : ℝ) :
    MemLp ((Ioo a b).indicator fun s : ℝ ↦ f (s : UnitAddCircle)) p volume := by
  rw [memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet]
  have hsub : Ioo a b ⊆ Ioc a (a + (Nat.ceil (b - a) : ℕ)) := fun x hx ↦
    ⟨hx.1, by linarith [Nat.le_ceil (b - a), hx.2]⟩
  refine (MemLp.comp_of_map ?_ AddCircle.measurable_mk'.aemeasurable).mono_measure
    (Measure.restrict_mono hsub le_rfl)
  rw [TauCeti.UnitAddCircle.map_coe_restrict_Ioc a ⌈b - a⌉₊]
  exact hf.smul_measure_nnreal

/-- **Continuous functions of period one are dense in `Lᵖ([0, 1); E)`** for finite `p`. -/
theorem exists_periodic_continuous_eLpNorm_sub_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u : ℝ → E} {p : ℝ≥0∞} (hp : p ≠ ∞)
    (hu : MemLp u p (volume.restrict (Ico (0 : ℝ) 1))) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ g : ℝ → E, Periodic g 1 ∧ Continuous g ∧
      eLpNorm (u - g) p (volume.restrict (Ico (0 : ℝ) 1)) ≤ ε := by
  -- Transport `u` to the circle through the chart `[0, 1)` and approximate it there.
  set e : UnitAddCircle → ℝ := fun x ↦ (AddCircle.equivIco 1 0 x : ℝ) with he_def
  have he : MeasurePreserving e volume (volume.restrict (Ico (0 : ℝ) 1)) :=
    ⟨measurable_subtypeVal.comp (AddCircle.measurableEquivIco 1 0).measurable, by
      simpa using AddCircle.map_coe_equivIco_volume (T := 1) 0⟩
  obtain ⟨G, hG, -⟩ := (hu.comp_measurePreserving he).exists_boundedContinuous_eLpNorm_sub_le hp hε
  have hGc : Continuous fun t : ℝ ↦ G t := G.continuous.comp QuotientAddGroup.continuous_mk
  refine ⟨fun t ↦ G t, fun t ↦ by simp, hGc, ?_⟩
  rw [← eLpNorm_comp_measurePreserving (hu.aestronglyMeasurable.sub hGc.aestronglyMeasurable) he]
  convert hG using 2
  ext x
  simp [he_def, AddCircle.coe_equivIco]

end MeasureTheory.MemLp
