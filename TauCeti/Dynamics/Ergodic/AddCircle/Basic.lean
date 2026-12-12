/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Ergodic.AddCircle
import TauCeti.Algebra.AddCircle
import TauCeti.Algebra.AddCircle.Fract
import TauCeti.MeasureTheory.Measure.AddCircle
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import TauCeti.Probability.Ergodic.PointwiseErgodic

/-!
# Visit frequencies for integer dilations of the unit circle

`AddCircle.ergodic_nsmul` and
`Ergodic.ae_tendsto_card_filter_iterate_mem_div_of_isProbabilityMeasure` give the
visit frequency on the circle. The quotient map of `AddCircle.measurePreserving_mk`
transfers the assertion to real fractional parts on a fundamental interval.

## References

* Glasscock, Merriman, Robertson and Smyth, Lesson 5, Theorem 11
  (the visit-frequency formulation of the pointwise ergodic theorem).
-/

public section

open Filter Set MeasureTheory
open scoped Topology

namespace TauCeti.NormalDigits

open Classical in
/-- For `b ≥ 2` and a Lebesgue-null-measurable target in `[0,1)`, the fraction of
indices `j < n` for which the fractional part of `b^j * x` lies in the target tends
to its Lebesgue measure for almost every `x ∈ [0,1)`. -/
theorem ae_tendsto_fract_frequency (b : ℕ) (hb : 1 < b) {S : Set ℝ}
    (hS : NullMeasurableSet S (volume.restrict (Ico (0 : ℝ) 1))) (hsub : S ⊆ Ico 0 1) :
    ∀ᵐ x ∂volume.restrict (Ico (0 : ℝ) 1), Tendsto (fun n : ℕ ↦
      (((Finset.range n).filter (fun j ↦ Int.fract ((b : ℝ) ^ j * x) ∈ S)).card : ℝ) / n)
      atTop (𝓝 (volume.real S)) := by
  let rep (u : AddCircle (1 : ℝ)) : ℝ := AddCircle.equivIco 1 0 u
  have hrep : MeasurePreserving rep volume (volume.restrict (Ico (0 : ℝ) 1)) := by
    refine ⟨measurable_subtypeVal.comp (AddCircle.measurableEquivIco 1 0).measurable, ?_⟩
    simpa only [zero_add] using AddCircle.map_coe_equivIco_volume (T := 1) 0
  have hfract (x : ℝ) : rep x = Int.fract x := AddCircle.coe_equivIco_one_apply_coe x
  have hmap : MeasurePreserving ((↑) : ℝ → AddCircle (1 : ℝ))
      (volume.restrict (Ico 0 1)) volume := by
    simpa only [zero_add] using AddCircle.measurePreserving_mk_Ico 1 0
  let T := rep ⁻¹' S
  have hT : NullMeasurableSet T volume := hS.preimage hrep.quasiMeasurePreserving
  have heq : volume.real T = volume.real S := by
    change volume.real (rep ⁻¹' S) = volume.real S
    rw [hrep.measureReal_preimage hS,
      measureReal_restrict_apply₀ hS, inter_eq_left.mpr hsub]
  have hvisit := Ergodic.ae_tendsto_card_filter_iterate_mem_div_of_isProbabilityMeasure
    (μ := volume) (s := T) (AddCircle.ergodic_nsmul (T := (1 : ℝ)) hb) hT
  filter_upwards [hmap.quasiMeasurePreserving.ae hvisit] with x hx
  rw [← heq]
  simpa only [AddCircle.iterate_nsmul_coe_real, T, mem_preimage, hfract] using hx

end TauCeti.NormalDigits
