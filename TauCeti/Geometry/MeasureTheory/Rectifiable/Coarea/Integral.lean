/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.MeasureTheory.Rectifiable.TangentialCoarea
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.MeasureTheory.Integral.MeasureFamily

/-!
# The coarea formula for the Bochner integral on rectifiable sets

Let `E` be a `μHE[k]`-null-measurable, countably `k`-rectifiable subset of a Euclidean space `V`,
of locally finite `k`-dimensional Hausdorff measure, and let `g : V → W` be locally Lipschitz on
`E`, with tangential coarea Jacobian `J`. For a function `w` with values in a real normed space such
that `J w` is integrable on `E`,

`∫_E J w dμHE[k] = ∫_W (∫_{E ∩ g⁻¹{y}} w dμHE[k - dim W]) dy`.

This is the Bochner form of
`LocallyLipschitzOn.lintegral_tangentialCoareaJacobian_mul_eq_lintegral_setLIntegral_fiber`. Its
hypotheses only concern `E`; the integrability of `w` on almost every fibre and of the fibre
integrals are conclusions. The function `w` itself need not be measurable, since it is arbitrary
where `J` vanishes, and this part of `E` is null in almost every fibre.

The formula for lower integrals says that the measure `J μHE[k]` on `E` is the integral over `W` of
the Hausdorff measures of the fibres, so
`MeasureTheory.integral_eq_integral_integral_of_measure_eq_lintegral` applies.

## Main declarations

* `LocallyLipschitzOn.ae_nullMeasurableSet_inter_preimage`: almost every fibre is null-measurable.
* `LocallyLipschitzOn.withDensity_tangentialCoareaJacobian_apply_eq_lintegral`: the measure
  `J μHE[k]` on `E` is the integral over `W` of the Hausdorff measures of the fibres, and
  `LocallyLipschitzOn.aemeasurable_restrict_inter_preimage_apply`: their measurability on each set.
* `LocallyLipschitzOn.ae_integrableOn_inter_preimage`: integrability on almost every fibre.
* `LocallyLipschitzOn.integrable_setIntegral_inter_preimage`: integrability of the fibre integrals.
* `LocallyLipschitzOn.integral_tangentialCoareaJacobian_smul_eq_integral_setIntegral_fiber`: the
  formula.

## References

* H. Federer, *Geometric Measure Theory*, 3.2.22 (the coarea formula on rectifiable sets).
-/

public section

open Filter MeasureTheory Measure Module Set TauCeti
open scoped ENNReal NNReal Topology

namespace LocallyLipschitzOn

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] {k : ℕ} {E : Set V} {g : V → W}

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
/-- Almost every fibre of a locally Lipschitz map on a `μHE[k]`-null-measurable set is
null-measurable for the Hausdorff measure of the fibre dimension. -/
theorem ae_nullMeasurableSet_inter_preimage (hg : LocallyLipschitzOn E g)
    (hEm : NullMeasurableSet E μHE[k]) :
    ∀ᵐ y : W, NullMeasurableSet (E ∩ g ⁻¹' {y}) μHE[k - finrank ℝ W] := by
  obtain ⟨E', hsub, hE'm, hE'⟩ := hEm.exists_measurable_subset_ae_eq
  filter_upwards [hg.ae_ae_mem_inter_preimage_of_ae volume le_add_tsub hE'.symm.subset] with y hy
  have hm : MeasurableSet (E' ∩ g ⁻¹' {y}) := by
    obtain ⟨C, hC, hCE⟩ := continuousOn_iff_isClosed.1 (hg.continuousOn.mono hsub) {y}
      isClosed_singleton
    rw [inter_comm, hCE]
    exact hC.measurableSet.inter hE'm
  refine hm.nullMeasurableSet.congr (Filter.EventuallySubset.antisymm
    (.of_forall fun x hx ↦ ⟨hsub hx.1, hx.2⟩) ?_)
  filter_upwards [hy] with x hx hxE
  exact ⟨hx hxE, hxE.2⟩

section Bochner

variable (hg : LocallyLipschitzOn E g) (hE : CountablyRectifiable k E)
  (hEm : NullMeasurableSet E μHE[k]) [IsLocallyFiniteMeasure (μHE[k].restrict E)]
include hg hE hEm

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The measure `J μHE[k]` on `E`, for the tangential coarea Jacobian `J` of `g`, is the integral
over `W` of the Hausdorff measures of the fibres of `g`. -/
theorem withDensity_tangentialCoareaJacobian_apply_eq_lintegral {t : Set V} (ht : MeasurableSet t) :
    (μHE[k].restrict E).withDensity (fun x ↦ ENNReal.ofReal (tangentialCoareaJacobian k E g x)) t =
      ∫⁻ y : W, μHE[k - finrank ℝ W].restrict (E ∩ g ⁻¹' {y}) t := by
  have h := hg.lintegral_tangentialCoareaJacobian_mul_eq_lintegral_setLIntegral_fiber hE hEm
    (w := t.indicator 1) (measurable_one.indicator ht).aemeasurable
  simp only [lintegral_indicator_one ht] at h
  rw [withDensity_apply _ ht, ← h, ← lintegral_indicator ht]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ t <;> simp [hx]

/-- The Hausdorff measures of the traces of a measurable set on the fibres of `g` in `E` are almost
everywhere measurable. -/
theorem aemeasurable_restrict_inter_preimage_apply {t : Set V} (ht : MeasurableSet t) :
    AEMeasurable fun y : W ↦ μHE[k - finrank ℝ W].restrict (E ∩ g ⁻¹' {y}) t := by
  simpa only [lintegral_indicator_one ht] using
    hg.aemeasurable_setLIntegral_fiber_of_countablyRectifiable hE hEm
      (w := t.indicator 1) (measurable_one.indicator ht).aemeasurable

omit [MeasurableSpace W] [BorelSpace W] in
/-- Integrability against `J μHE[k]` is integrability of the product with `J`. -/
private theorem integrable_withDensity_iff {w : V → F} :
    Integrable w ((μHE[k].restrict E).withDensity
        fun x ↦ ENNReal.ofReal (tangentialCoareaJacobian k E g x)) ↔
      IntegrableOn (fun x ↦ tangentialCoareaJacobian k E g x • w x) E μHE[k] := by
  rw [integrable_withDensity_iff_integrable_smul₀'
    (hg.aemeasurable_tangentialCoareaJacobian hE hEm).ennreal_ofReal
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (tangentialCoareaJacobian_nonneg k E g _)]
  rfl

/-- If `J w` is integrable on `E`, where `J` is the tangential coarea Jacobian of `g`, then `w` is
integrable on almost every fibre of `g`. -/
theorem ae_integrableOn_inter_preimage {w : V → F}
    (hint : IntegrableOn (fun x ↦ tangentialCoareaJacobian k E g x • w x) E μHE[k]) :
    ∀ᵐ y : W, IntegrableOn w (E ∩ g ⁻¹' {y}) μHE[k - finrank ℝ W] :=
  ae_integrable_of_measure_eq_lintegral
    (fun _ ↦ hg.aemeasurable_restrict_inter_preimage_apply hE hEm)
    (fun _ ↦ hg.withDensity_tangentialCoareaJacobian_apply_eq_lintegral hE hEm)
    ((hg.integrable_withDensity_iff hE hEm).2 hint)

/-- If `J w` is integrable on `E`, the integrals of `w` over the fibres of `g` are integrable. -/
theorem integrable_setIntegral_inter_preimage {w : V → F}
    (hint : IntegrableOn (fun x ↦ tangentialCoareaJacobian k E g x • w x) E μHE[k]) :
    Integrable fun y : W ↦ ∫ x in E ∩ g ⁻¹' {y}, w x ∂μHE[k - finrank ℝ W] :=
  integrable_integral_of_measure_eq_lintegral
    (fun _ ↦ hg.aemeasurable_restrict_inter_preimage_apply hE hEm)
    (fun _ ↦ hg.withDensity_tangentialCoareaJacobian_apply_eq_lintegral hE hEm)
    ((hg.integrable_withDensity_iff hE hEm).2 hint)

/-- **The weighted coarea formula for the Bochner integral.** Let `g : V → W` be locally Lipschitz
on a null-measurable, countably `k`-rectifiable set `E` of locally finite measure, with tangential
coarea Jacobian `J`. If `J w` is integrable on `E`, its integral over `E` is the integral over `W`
of the integrals of `w` over the fibres of `g` in `E`. -/
theorem integral_tangentialCoareaJacobian_smul_eq_integral_setIntegral_fiber {w : V → F}
    (hint : IntegrableOn (fun x ↦ tangentialCoareaJacobian k E g x • w x) E μHE[k]) :
    ∫ x in E, tangentialCoareaJacobian k E g x • w x ∂μHE[k] =
      ∫ y : W, ∫ x in E ∩ g ⁻¹' {y}, w x ∂μHE[k - finrank ℝ W] := by
  rw [← integral_eq_integral_integral_of_measure_eq_lintegral
      (fun _ ↦ hg.aemeasurable_restrict_inter_preimage_apply hE hEm)
      (fun _ ↦ hg.withDensity_tangentialCoareaJacobian_apply_eq_lintegral hE hEm)
      ((hg.integrable_withDensity_iff hE hEm).2 hint),
    integral_withDensity_eq_integral_toReal_smul₀
      (hg.aemeasurable_tangentialCoareaJacobian hE hEm).ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (tangentialCoareaJacobian_nonneg k E g _)]

end Bochner

end LocallyLipschitzOn
