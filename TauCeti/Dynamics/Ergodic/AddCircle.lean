/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Ergodic.AddCircle
public import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Probability.Ergodic.PointwiseErgodic

/-!
# Visit frequencies for integer dilations of the unit circle

For an integer base greater than one, almost every orbit visits each fixed measurable
target with limiting frequency equal to its measure. The half-open fundamental interval
transfers this assertion to real fractional parts.
-/

public section

open Filter Set MeasureTheory
open scoped Topology

namespace TauCeti.NormalDigits

open Classical in
/-- For a fixed measurable target, the frequency of visits by the iterated multiplication-by-base
map converges almost everywhere to the target's normalized circle measure. -/
theorem ae_tendsto_nsmul_visit_frequency (b : ℕ) (hb : 1 < b)
    (T : Set (AddCircle (1 : ℝ))) (hT : MeasurableSet T) :
    ∀ᵐ u ∂volume,
      Tendsto (fun n : ℕ ↦ (((Finset.range n).filter
        (fun j ↦ (fun y : AddCircle (1 : ℝ) ↦ b • y)^[j] u ∈ T)).card : ℝ) / n)
        atTop (𝓝 (volume.real T)) := by
  let : IsProbabilityMeasure (volume : Measure (AddCircle (1 : ℝ))) :=
    ⟨by simp [AddCircle.measure_univ]⟩
  have he : Ergodic (fun y : AddCircle (1 : ℝ) ↦ b • y) :=
    AddCircle.ergodic_nsmul (T := (1 : ℝ)) hb
  exact Ergodic.ae_tendsto_card_filter_iterate_mem_div_of_isProbabilityMeasure
    (μ := volume) (s := T) (T := fun y : AddCircle (1 : ℝ) ↦ b • y) he hT.nullMeasurableSet

/-- Iterating multiplication by a natural base on a real class multiplies its lift by the
corresponding power of the base. -/
theorem iterate_nsmul_coe_real (b j : ℕ) (x : ℝ) :
    (fun y : AddCircle (1 : ℝ) ↦ b • y)^[j] (x : AddCircle (1 : ℝ)) =
      (((b : ℝ) ^ j * x : ℝ) : AddCircle (1 : ℝ)) := by
  rw [smul_iterate_apply, ← AddCircle.coe_nsmul, nsmul_eq_mul, Nat.cast_pow]

open Classical in
/-- Transfer circle orbit frequencies to the fractional parts of real dilates on the
half-open fundamental interval, including measurable sets containing zero. -/
theorem ae_tendsto_fract_frequency (b : ℕ) (hb : 1 < b) {S : Set ℝ} (hS : MeasurableSet S)
    (hsub : S ⊆ Ico 0 1) :
    ∀ᵐ x ∂volume.restrict (Ico (0 : ℝ) 1), Tendsto (fun n : ℕ ↦
      (((Finset.range n).filter (fun j ↦ Int.fract ((b : ℝ) ^ j * x) ∈ S)).card : ℝ) / n)
      atTop (𝓝 (volume.real S)) := by
  let rep (u : AddCircle (1 : ℝ)) : ℝ := AddCircle.measurableEquivIco 1 0 u
  have hrep : Measurable rep :=
    measurable_subtypeVal.comp (AddCircle.measurableEquivIco 1 0).measurable
  have hfract (x : ℝ) : rep x = Int.fract x := by
    -- The measurable equivalence has `equivIco` as its underlying equivalence.
    change (AddCircle.equivIco 1 0 (QuotientAddGroup.mk x) : ℝ) = _
    simp
  have hmap : MeasurePreserving ((↑) : ℝ → AddCircle (1 : ℝ))
      (volume.restrict (Ico 0 1)) volume := by
    rw [restrict_Ico_eq_restrict_Ioc]
    simpa using AddCircle.measurePreserving_mk 1 0
  let T := rep ⁻¹' S
  have hT : MeasurableSet T := hrep hS
  have hpre : ((↑) : ℝ → AddCircle (1 : ℝ)) ⁻¹' T ∩ Ico 0 1 = S := by
    ext x
    simp only [T, mem_inter_iff, mem_preimage]
    rw [hfract]
    constructor
    · rintro ⟨hx, hI⟩
      rwa [Int.fract_eq_self.mpr hI] at hx
    · intro hx
      exact ⟨by rwa [Int.fract_eq_self.mpr (hsub hx)], hsub hx⟩
  have heq : volume.real T = volume.real S := by
    simp only [Measure.real]
    rw [← hmap.measure_preimage hT.nullMeasurableSet,
      Measure.restrict_apply (hmap.measurable hT), hpre]
  have hvisit := ae_tendsto_nsmul_visit_frequency b hb T hT
  filter_upwards [hmap.quasiMeasurePreserving.ae hvisit] with x hx
  rw [← heq]
  simpa only [iterate_nsmul_coe_real, T, mem_preimage, hfract] using hx

end TauCeti.NormalDigits
