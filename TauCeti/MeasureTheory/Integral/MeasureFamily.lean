/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.MeasureTheory.Integral.Measurable

/-!
# Integrating against a measure disintegrated into a family of measures

Let `κ y` be measures on `β` indexed by a measure space `(α, ν)`, such that `y ↦ κ y t` is almost
everywhere measurable for every measurable set `t`, and let `M` be the measure on `β` with
`M t = ∫⁻ y, κ y t ∂ν`. For a function `f` with values in a real normed space that is integrable
against `M`, the Bochner integral is iterated:

`∫ x, f x ∂M = ∫ y, ∫ x, f x ∂κ y ∂ν`.

`MeasureTheory.Measure.integral_bind` is the same formula for a family that is almost everywhere
measurable as a map to `Measure β`. Here measurability is only required for each set `t`
separately, with an exceptional null set that may depend on `t`. This is what the coarea formula
gives for the Hausdorff measures of the fibres of a map.

## Main declarations

* `MeasureTheory.ae_ae_of_measure_eq_lintegral`: what holds almost everywhere for `M` holds almost
  everywhere for almost every `κ y`.
* `MeasureTheory.lintegral_eq_lintegral_lintegral_of_measure_eq_lintegral`: the formula for the
  lower integral.
* `MeasureTheory.aemeasurable_lintegral_of_measure_eq_lintegral`: measurability of the inner lower
  integral.
* `MeasureTheory.ae_integrable_of_measure_eq_lintegral`: integrability against almost every `κ y`.
* `MeasureTheory.integrable_integral_of_measure_eq_lintegral`: integrability of the inner integral.
* `MeasureTheory.integral_eq_integral_integral_of_measure_eq_lintegral`: the formula for the Bochner
  integral.
-/

public section

open Filter Set
open scoped ENNReal

namespace MeasureTheory

variable {α β F : Type*} [MeasurableSpace α] [MeasurableSpace β] [NormedAddCommGroup F]
  {κ : α → Measure β} {ν : Measure α} {M : Measure β}
  (hκ : ∀ t, MeasurableSet t → AEMeasurable (fun y ↦ κ y t) ν)
  (hM : ∀ t, MeasurableSet t → M t = ∫⁻ y, κ y t ∂ν)
include hκ hM

/-- A property that holds almost everywhere for `M` holds almost everywhere for almost every
`κ y`. -/
theorem ae_ae_of_measure_eq_lintegral {p : β → Prop} (hp : ∀ᵐ x ∂M, p x) :
    ∀ᵐ y ∂ν, ∀ᵐ x ∂κ y, p x := by
  have hm := measurableSet_toMeasurable M {x | ¬p x}
  have h0 : ∫⁻ y, κ y (toMeasurable M {x | ¬p x}) ∂ν = 0 := by
    rw [← hM _ hm, measure_toMeasurable]
    exact hp
  filter_upwards [(lintegral_eq_zero_iff' (hκ _ hm)).1 h0] with y hy
  exact measure_mono_null (subset_toMeasurable _ _) hy

/-- The lower integral against `M` is the iterated lower integral. -/
theorem lintegral_eq_lintegral_lintegral_of_measure_eq_lintegral {g : β → ℝ≥0∞}
    (hg : AEMeasurable g M) : ∫⁻ x, g x ∂M = ∫⁻ y, ∫⁻ x, g x ∂κ y ∂ν := by
  wlog hgm : Measurable g generalizing g
  · rw [lintegral_congr_ae hg.ae_eq_mk, this hg.measurable_mk.aemeasurable hg.measurable_mk]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_ae_of_measure_eq_lintegral hκ hM hg.ae_eq_mk] with y hy
    exact (lintegral_congr_ae hy).symm
  clear hg
  refine Measurable.ennreal_induction ?_ ?_ ?_ hgm
  · intro c t ht
    simp_rw [lintegral_indicator_const ht]
    rw [lintegral_const_mul'' c (hκ t ht), hM t ht]
  · intro g h _ hg _ ihg ihh
    simp_rw [Pi.add_apply, lintegral_add_left hg]
    rw [lintegral_add_left' (hg.aemeasurable_lintegral_of_aemeasurable_measure hκ), ihg, ihh]
  · intro g hg hmono ih
    simp_rw [lintegral_iSup hg hmono, ih]
    exact (lintegral_iSup' (fun n ↦ (hg n).aemeasurable_lintegral_of_aemeasurable_measure hκ)
      (.of_forall fun y i j hij ↦ lintegral_mono (hmono hij))).symm

/-- The inner lower integrals of an almost everywhere measurable function are almost everywhere
measurable. -/
theorem aemeasurable_lintegral_of_measure_eq_lintegral {g : β → ℝ≥0∞} (hg : AEMeasurable g M) :
    AEMeasurable (fun y ↦ ∫⁻ x, g x ∂κ y) ν := by
  refine (hg.measurable_mk.aemeasurable_lintegral_of_aemeasurable_measure hκ).congr ?_
  filter_upwards [ae_ae_of_measure_eq_lintegral hκ hM hg.ae_eq_mk] with y hy
  exact (lintegral_congr_ae hy).symm

/-- A function integrable against `M` is integrable against almost every `κ y`. -/
theorem ae_integrable_of_measure_eq_lintegral {f : β → F} (hf : Integrable f M) :
    ∀ᵐ y ∂ν, Integrable f (κ y) := by
  have hfin : ∫⁻ y, ∫⁻ x, ‖f x‖ₑ ∂κ y ∂ν ≠ ∞ := by
    rw [← lintegral_eq_lintegral_lintegral_of_measure_eq_lintegral hκ hM
      hf.aestronglyMeasurable.eNorm]
    exact hf.hasFiniteIntegral.ne
  filter_upwards [ae_ae_of_measure_eq_lintegral hκ hM hf.aestronglyMeasurable.ae_eq_mk,
    ae_lt_top' (aemeasurable_lintegral_of_measure_eq_lintegral hκ hM
      hf.aestronglyMeasurable.eNorm) hfin] with y h1 h2
  exact ⟨⟨_, hf.aestronglyMeasurable.stronglyMeasurable_mk, h1⟩, h2⟩

variable [NormedSpace ℝ F]

/-- The inner integrals of a function integrable against `M` are integrable. -/
theorem integrable_integral_of_measure_eq_lintegral {f : β → F} (hf : Integrable f M) :
    Integrable (fun y ↦ ∫ x, f x ∂κ y) ν := by
  have hfm := hf.aestronglyMeasurable
  refine ⟨(hfm.stronglyMeasurable_mk.aestronglyMeasurable_integral_of_aemeasurable_measure
    hκ).congr ?_, ?_⟩
  · filter_upwards [ae_ae_of_measure_eq_lintegral hκ hM hfm.ae_eq_mk] with y hy
    exact (integral_congr_ae hy).symm
  · refine (lintegral_mono fun y ↦ eNorm_integral_le_lintegral_eNorm f).trans_lt ?_
    rw [← lintegral_eq_lintegral_lintegral_of_measure_eq_lintegral hκ hM hfm.eNorm]
    exact hf.hasFiniteIntegral

/-- The iterated integral of a real-valued function, by splitting it into its positive and negative
parts. -/
private theorem integral_eq_integral_integral_of_measure_eq_lintegral_real {f : β → ℝ}
    (hf : Integrable f M) : ∫ x, f x ∂M = ∫ y, ∫ x, f x ∂κ y ∂ν := by
  have key {f : β → ℝ} (hf : Integrable f M) :
      Integrable (fun y ↦ (∫⁻ x, ENNReal.ofReal (f x) ∂κ y).toReal) ν ∧
        ∫ y, (∫⁻ x, ENNReal.ofReal (f x) ∂κ y).toReal ∂ν =
          (∫⁻ x, ENNReal.ofReal (f x) ∂M).toReal := by
    have hfm := hf.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    have hm := aemeasurable_lintegral_of_measure_eq_lintegral hκ hM hfm
    have heq := lintegral_eq_lintegral_lintegral_of_measure_eq_lintegral hκ hM hfm
    have hfin := heq ▸ hf.lintegral_lt_top.ne
    exact ⟨integrable_toReal_of_lintegral_ne_top hm hfin,
      by rw [integral_toReal hm (ae_lt_top' hm hfin), heq]⟩
  obtain ⟨hpi, hp⟩ := key hf
  obtain ⟨hni, hn⟩ := key hf.neg
  simp only [Pi.neg_apply] at hni hn
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf, ← hp, ← hn, ← integral_sub hpi hni]
  refine integral_congr_ae ?_
  filter_upwards [ae_integrable_of_measure_eq_lintegral hκ hM hf] with y hy
  exact (integral_eq_lintegral_pos_part_sub_lintegral_neg_part hy).symm

/-- **The iterated Bochner integral.** If `M t = ∫⁻ y, κ y t ∂ν` for every measurable set `t`, the
integral against `M` of an integrable function is the integral over `ν` of its integrals against
the measures `κ y`. -/
theorem integral_eq_integral_integral_of_measure_eq_lintegral {f : β → F} (hf : Integrable f M) :
    ∫ x, f x ∂M = ∫ y, ∫ x, f x ∂κ y ∂ν := by
  by_cases hF : CompleteSpace F; swap
  · simp [integral_of_not_completeSpace hF]
  -- Continuous functionals reduce the formula to real-valued functions.
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun L ↦ ?_
  rw [← L.integral_comp_comm hf,
    ← L.integral_comp_comm (integrable_integral_of_measure_eq_lintegral hκ hM hf),
    integral_eq_integral_integral_of_measure_eq_lintegral_real hκ hM (L.integrable_comp hf)]
  refine integral_congr_ae ?_
  filter_upwards [ae_integrable_of_measure_eq_lintegral hκ hM hf] with y hy
  exact L.integral_comp_comm hy

end MeasureTheory
