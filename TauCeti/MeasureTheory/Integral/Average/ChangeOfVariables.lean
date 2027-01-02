/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Averages under changes of variables, scalar multiples and products of measures

Averages are unchanged when the measure is multiplied by a positive finite scalar. They are also
unchanged by a change of variables that rescales the measure by a constant factor, such as an
affine homothety of a finite-dimensional space with its Haar measure: if a measurable equivalence
`e` pushes `μ` forward to `a • ν` with `0 < a < ∞`, then the average of `f ∘ e` over `e ⁻¹' s`
with respect to `μ` is the average of `f` over `s` with respect to `ν`. Similarly, for a measurable
set `s`, the average of `g` over `s` with respect to the push-forward of `μ` by a measurable map `f`
is the average of `g ∘ f` over `f ⁻¹' s` with respect to `μ`. The average of an integrable function
over a rectangle `s ×ˢ t` with respect to a product measure is an iterated average. If `s` and `t`
have positive finite measure, `f` is integrable on `s` and `g` is integrable on `t`, then the
average of `f x - g y` over `s ×ˢ t` is the average of `f` over `s` minus the average of `g` over
`t`.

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
* `TauCeti.laverage_smul_measure`, `TauCeti.average_smul_measure`,
  `TauCeti.setLAverage_smul_measure`, `TauCeti.setAverage_smul_measure`: averages are unchanged
  when the measure is multiplied by a positive finite scalar.
* `TauCeti.setAverage_prod`: the average of an integrable function over a rectangle is an iterated
  average.
* `TauCeti.setAverage_prod_fst_sub_snd`: the average of `f x - g y` over a rectangle `s ×ˢ t` is the
  difference of the averages, for `s` and `t` of positive finite measure, `f` integrable on `s` and
  `g` integrable on `t`.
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

end Map

section Prod

variable {X Y F : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
  [SFinite μ] [SFinite ν] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Fubini for averages.** The average over a rectangle `s ×ˢ t` of an integrable function is the
average over `s` of its averages over `t`. -/
theorem setAverage_prod {f : X × Y → F} {s : Set X} {t : Set Y}
    (hf : IntegrableOn f (s ×ˢ t) (μ.prod ν)) :
    ⨍ z in s ×ˢ t, f z ∂μ.prod ν = ⨍ x in s, ⨍ y in t, f (x, y) ∂ν ∂μ := by
  simp only [setAverage_eq, setIntegral_prod f hf, measureReal_prod_prod, integral_smul, smul_smul,
    mul_inv]

/-- The average of `f x - g y` over a product of two sets of positive finite measure is the
difference of the averages of `f` and `g`, for `f` and `g` integrable on these sets. -/
theorem setAverage_prod_fst_sub_snd {f : X → F} {g : Y → F} {s : Set X} {t : Set Y}
    (hs₀ : μ s ≠ 0) (hs : μ s ≠ ∞) (ht₀ : ν t ≠ 0) (ht : ν t ≠ ∞) (hf : IntegrableOn f s μ)
    (hg : IntegrableOn g t ν) :
    ⨍ z in s ×ˢ t, (f z.1 - g z.2) ∂μ.prod ν = ⨍ x in s, f x ∂μ - ⨍ y in t, g y ∂ν := by
  have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.2 hs
  have : IsFiniteMeasure (ν.restrict t) := isFiniteMeasure_restrict.2 ht
  have hs' : μ.real s ≠ 0 := (ENNReal.toReal_pos hs₀ hs).ne'
  have ht' : ν.real t ≠ 0 := (ENNReal.toReal_pos ht₀ ht).ne'
  rw [setAverage_eq, ← Measure.prod_restrict, measureReal_prod_prod,
    integral_sub (hf.integrable.comp_fst _) (hg.integrable.comp_snd _), integral_fun_fst,
    integral_fun_snd]
  simp only [setAverage_eq, measureReal_restrict_apply_univ, smul_sub, smul_smul]
  congr 2 <;> field_simp

end Prod

end TauCeti
