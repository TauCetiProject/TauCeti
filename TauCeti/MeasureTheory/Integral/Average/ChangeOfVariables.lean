/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Probability.IdentDistrib

/-!
# Averages under changes of variables and scalar multiples of measures

Averages are unchanged when the measure is multiplied by a positive finite scalar. They are also
unchanged by a change of variables that rescales the measure by a constant factor, such as an
affine homothety of a finite-dimensional space with its Haar measure: if a measurable equivalence
`e` pushes `μ` forward to `a • ν` with `0 < a < ∞`, then the average of `f ∘ e` over `e ⁻¹' s`
with respect to `μ` is the average of `f` over `s` with respect to `ν`. Similarly, for a measurable
set `s`, the average of `g` over `s` with respect to the push-forward of `μ` by a measurable map `f`
is the average of `g ∘ f` over `f ⁻¹' s` with respect to `μ`.

## Main results

* `TauCeti.setLIntegral_comp_preimage_of_map_eq_smul`,
  `TauCeti.setIntegral_comp_preimage_of_map_eq_smul`,
  `TauCeti.setLAverage_comp_preimage_of_map_eq_smul`,
  `TauCeti.setAverage_comp_preimage_of_map_eq_smul`,
  `TauCeti.setLAverage_enorm_sub_setAverage_rpow_comp_preimage_of_map_eq_smul`,
  `TauCeti.setLAverage_enorm_sub_setAverage_comp_preimage_of_map_eq_smul`: integrals, averages
  and mean oscillations (of order `p` and of order one) under a measurable equivalence that
  rescales the measure by a constant.
* `TauCeti.setAverage_map`: averages with respect to a push-forward measure.
* `ProbabilityTheory.IdentDistrib.average_eq`: identically distributed functions have the same
  average.
* `TauCeti.laverage_smul_measure`, `TauCeti.average_smul_measure`,
  `TauCeti.setLAverage_smul_measure`, `TauCeti.setAverage_smul_measure`: averages are unchanged
  when the measure is multiplied by a positive finite scalar.
-/

public section

namespace TauCeti

open _root_.MeasureTheory
open scoped ENNReal

section ChangeOfVariables

variable {X Y F : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {e : X ≃ᵐ Y} {a : ℝ≥0∞}

/-- If a measurable equivalence `e` pushes `μ` forward to `a • ν`, then the lower integral of
`g ∘ e` over `e ⁻¹' s` with respect to `μ` is `a` times the lower integral of `g` over `s` with
respect to `ν`. -/
theorem setLIntegral_comp_preimage_of_map_eq_smul (he : μ.map e = a • ν) (g : Y → ℝ≥0∞)
    (s : Set Y) : ∫⁻ x in e ⁻¹' s, g (e x) ∂μ = a * ∫⁻ y in s, g y ∂ν := by
  rw [← lintegral_map_equiv, ← e.measurableEmbedding.restrict_map, he, Measure.restrict_smul,
    lintegral_smul_measure, smul_eq_mul]

/-- Averages of nonnegative functions are invariant under a measurable equivalence `e` that pushes
`μ` forward to a positive finite multiple of `ν`. -/
theorem setLAverage_comp_preimage_of_map_eq_smul (he : μ.map e = a • ν) (ha : a ≠ 0)
    (ha' : a ≠ ∞) (g : Y → ℝ≥0∞) (s : Set Y) :
    ⨍⁻ x in e ⁻¹' s, g (e x) ∂μ = ⨍⁻ y in s, g y ∂ν := by
  rw [setLAverage_eq, setLAverage_eq, setLIntegral_comp_preimage_of_map_eq_smul he,
    ← e.map_apply, he, _root_.smul_apply, smul_eq_mul, ENNReal.mul_div_mul_left _ _ ha ha']

/-- If a measurable equivalence `e` pushes `μ` forward to `a • ν`, then the integral of `f ∘ e`
over `e ⁻¹' s` with respect to `μ` is `a.toReal` times the integral of `f` over `s` with respect
to `ν`. -/
theorem setIntegral_comp_preimage_of_map_eq_smul (he : μ.map e = a • ν) (f : Y → F) (s : Set Y) :
    ∫ x in e ⁻¹' s, f (e x) ∂μ = a.toReal • ∫ y in s, f y ∂ν := by
  rw [← setIntegral_map_equiv, he, Measure.restrict_smul, integral_smul_measure]

/-- Averages are invariant under a measurable equivalence `e` that pushes `μ` forward to a
positive finite multiple of `ν`. -/
theorem setAverage_comp_preimage_of_map_eq_smul (he : μ.map e = a • ν) (ha : a ≠ 0)
    (ha' : a ≠ ∞) (f : Y → F) (s : Set Y) :
    ⨍ x in e ⁻¹' s, f (e x) ∂μ = ⨍ y in s, f y ∂ν := by
  have hmeas : μ.real (e ⁻¹' s) = a.toReal * ν.real s := by
    rw [measureReal_def, ← e.map_apply, he, _root_.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
      measureReal_def]
  rw [setAverage_eq, setAverage_eq, setIntegral_comp_preimage_of_map_eq_smul he, hmeas,
    smul_smul, mul_inv_rev, inv_mul_cancel_right₀ (ENNReal.toReal_ne_zero.2 ⟨ha, ha'⟩)]

/-- Mean oscillations of order `p` are invariant under a measurable equivalence `e` that pushes `μ`
forward to a positive finite multiple of `ν`: the average of `‖f ∘ e - (f ∘ e)_{e ⁻¹' s}‖ₑ ^ p`
over `e ⁻¹' s` is the average of `‖f - f_s‖ₑ ^ p` over `s`. -/
theorem setLAverage_enorm_sub_setAverage_rpow_comp_preimage_of_map_eq_smul
    (he : μ.map e = a • ν) (ha : a ≠ 0) (ha' : a ≠ ∞) (f : Y → F) (s : Set Y) (p : ℝ) :
    ⨍⁻ x in e ⁻¹' s, ‖f (e x) - ⨍ z in e ⁻¹' s, f (e z) ∂μ‖ₑ ^ p ∂μ =
      ⨍⁻ y in s, ‖f y - ⨍ z in s, f z ∂ν‖ₑ ^ p ∂ν := by
  rw [setAverage_comp_preimage_of_map_eq_smul he ha ha' f s]
  exact setLAverage_comp_preimage_of_map_eq_smul he ha ha'
    (fun y => ‖f y - ⨍ z in s, f z ∂ν‖ₑ ^ p) s

/-- Mean oscillations are invariant under a measurable equivalence `e` that pushes `μ` forward to
a positive finite multiple of `ν`: the mean oscillation of `f ∘ e` on `e ⁻¹' s` is that of `f`
on `s`. -/
theorem setLAverage_enorm_sub_setAverage_comp_preimage_of_map_eq_smul (he : μ.map e = a • ν)
    (ha : a ≠ 0) (ha' : a ≠ ∞) (f : Y → F) (s : Set Y) :
    ⨍⁻ x in e ⁻¹' s, ‖f (e x) - ⨍ z in e ⁻¹' s, f (e z) ∂μ‖ₑ ∂μ =
      ⨍⁻ y in s, ‖f y - ⨍ z in s, f z ∂ν‖ₑ ∂ν := by
  simpa using setLAverage_enorm_sub_setAverage_rpow_comp_preimage_of_map_eq_smul he ha ha' f s 1

end ChangeOfVariables

section SMulMeasure

variable {X F : Type*} [MeasurableSpace X] {μ : Measure X} {a : ℝ≥0∞}
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The lower average is unchanged when the measure is multiplied by a positive finite
scalar. -/
@[simp]
theorem laverage_smul_measure (ha : a ≠ 0) (ha' : a ≠ ∞) (g : X → ℝ≥0∞) :
    ⨍⁻ x, g x ∂(a • μ) = ⨍⁻ x, g x ∂μ := by
  -- The identity change of variables reuses the scalar cancellation proved above.
  -- Unfolding refl only normalizes its function and preimage of the whole space.
  simpa [MeasurableEquiv.refl] using
    setLAverage_comp_preimage_of_map_eq_smul (μ := a • μ) (ν := μ)
      (e := MeasurableEquiv.refl X) (by simp [MeasurableEquiv.refl]) ha ha' g Set.univ

/-- The lower average over a set is unchanged when the measure is multiplied by a positive finite
scalar. -/
theorem setLAverage_smul_measure (ha : a ≠ 0) (ha' : a ≠ ∞) (g : X → ℝ≥0∞) (s : Set X) :
    ⨍⁻ x in s, g x ∂(a • μ) = ⨍⁻ x in s, g x ∂μ := by
  simp only [Measure.restrict_smul, laverage_smul_measure ha ha']

/-- The average is unchanged when the measure is multiplied by a positive finite
scalar. -/
@[simp]
theorem average_smul_measure (ha : a ≠ 0) (ha' : a ≠ ∞) (f : X → F) :
    ⨍ x, f x ∂(a • μ) = ⨍ x, f x ∂μ := by
  -- Specialize the same transport identity rather than duplicate its scalar arithmetic;
  -- unfolding refl identifies its function and whole-space preimage with the identity.
  simpa [MeasurableEquiv.refl] using
    setAverage_comp_preimage_of_map_eq_smul (μ := a • μ) (ν := μ)
      (e := MeasurableEquiv.refl X) (by simp [MeasurableEquiv.refl]) ha ha' f Set.univ

/-- The average over a set is unchanged when the measure is multiplied by a positive finite
scalar. -/
theorem setAverage_smul_measure (ha : a ≠ 0) (ha' : a ≠ ∞) (f : X → F) (s : Set X) :
    ⨍ x in s, f x ∂(a • μ) = ⨍ x in s, f x ∂μ := by
  simp only [Measure.restrict_smul, average_smul_measure ha ha']

end SMulMeasure

section Map

variable {X Y F : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Averages under a push-forward.** The average of `g` over a measurable set `s` with respect
to the push-forward of `μ` by `f` is the average of `g ∘ f` over `f ⁻¹' s` with respect to `μ`. -/
theorem setAverage_map {f : X → Y} (hf : AEMeasurable f μ) {g : Y → F}
    (hg : AEStronglyMeasurable g (μ.map f)) {s : Set Y} (hs : MeasurableSet s) :
    ⨍ y in s, g y ∂(μ.map f) = ⨍ x in f ⁻¹' s, g (f x) ∂μ := by
  rw [setAverage_eq, setAverage_eq, setIntegral_map hs hg hf, measureReal_def, measureReal_def,
    Measure.map_apply_of_aemeasurable hf hs]

/-- Identically distributed functions have the same average, for measures of any total mass. -/
theorem _root_.ProbabilityTheory.IdentDistrib.average_eq {ν : Measure Y} [MeasurableSpace F]
    [BorelSpace F] {f : X → F} {g : Y → F} (h : ProbabilityTheory.IdentDistrib f g μ ν) :
    ⨍ x, f x ∂μ = ⨍ y, g y ∂ν := by
  have huniv : μ Set.univ = ν Set.univ := by simpa using h.measure_mem_eq MeasurableSet.univ
  rw [MeasureTheory.average_eq, MeasureTheory.average_eq, h.integral_eq, measureReal_def,
    measureReal_def, huniv]

end Map

end TauCeti
