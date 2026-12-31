/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Haar.MultHaar
import TauCeti.MeasureTheory.Integral.Lebesgue.Norm

/-!
# Upper half-space measure and square-function measure

On a measurable space `(X, μ)`, the upper half-space `X × (0, ∞)` is realized inside `X × ℝ` with
the product measure `dμ(y) dt / t` (`μ.upperHalfSpaceMeasure = μ.prod TauCeti.multHaar`). For
`F : X × ℝ → E`, `μ.squareFunctionMeasure F` is `‖F p‖ₑ² dμ(y) dt / t`, used in BMO,
Carleson-measure, and tent-space theory.

## Main definitions

* `MeasureTheory.Measure.upperHalfSpaceMeasure`: the product measure `μ.prod TauCeti.multHaar` on
  `X × ℝ`.
* `MeasureTheory.Measure.squareFunctionMeasure`: the weighted measure `‖F p‖ₑ² dμ(y) dt / t` on
  `X × ℝ`.

## Main results

* `MeasureTheory.Measure.upperHalfSpaceMeasure_prod`,
  `MeasureTheory.Measure.upperHalfSpaceMeasure_prod_Ioo`,
  `MeasureTheory.Measure.upperHalfSpaceMeasure_prod_Ioo_mul`: measure of `s ×ˢ t`, `s ×ˢ Ioo a b`
  and `s ×ˢ Ioo a (c * a)`.
* `MeasureTheory.Measure.ae_snd_pos_upperHalfSpaceMeasure`: `μ.upperHalfSpaceMeasure`-a.e. point
  has `0 < p.2`.
* `MeasureTheory.Measure.lintegral_upperHalfSpaceMeasure`,
  `MeasureTheory.Measure.upperHalfSpaceMeasure_eq_withDensity`,
  `MeasureTheory.Measure.lintegral_upperHalfSpaceMeasure_eq_setLIntegral`: Tonelli and
  `μ.prod volume` density formulas for `μ.upperHalfSpaceMeasure`.
* `MeasureTheory.Measure.squareFunctionMeasure_absolutelyContinuous`,
  `MeasureTheory.Measure.squareFunctionMeasure_snd_nonpos`,
  `MeasureTheory.Measure.ae_snd_pos_squareFunctionMeasure`,
  `MeasureTheory.Measure.lintegral_squareFunctionMeasure`: absolute continuity, positive-height
  support, and lower integration for `μ.squareFunctionMeasure F`.
* `MeasureTheory.Measure.squareFunctionMeasure_const_smul`,
  `MeasureTheory.Measure.squareFunctionMeasure_add_rpow_le`: homogeneity, and Minkowski's
  inequality for the square root of `μ.squareFunctionMeasure F s` on any set `s`.

## References

* R. R. Coifman, Y. Meyer and E. M. Stein, *Some new function spaces and their applications to
  harmonic analysis*, J. Funct. Anal. **62** (1985), 304–335.
-/

public section

namespace MeasureTheory.Measure

open TauCeti Set
open scoped ENNReal

section UpperHalfSpaceMeasure
variable {X : Type*} [MeasurableSpace X]

/-- The upper half-space measure `dμ(y) dt / t` on `X × (0, ∞)`, realized on `X × ℝ` as
`μ.prod TauCeti.multHaar`. -/
noncomputable def upperHalfSpaceMeasure (μ : Measure X) : Measure (X × ℝ) := μ.prod multHaar

/-- Unfolding lemma for `MeasureTheory.Measure.upperHalfSpaceMeasure`. -/
theorem upperHalfSpaceMeasure_def (μ : Measure X) :
    μ.upperHalfSpaceMeasure = μ.prod multHaar := (rfl)

instance {μ : Measure X} [SFinite μ] : SFinite μ.upperHalfSpaceMeasure := by
  rw [upperHalfSpaceMeasure_def]; infer_instance

instance {μ : Measure X} [SigmaFinite μ] : SigmaFinite μ.upperHalfSpaceMeasure := by
  rw [upperHalfSpaceMeasure_def]; infer_instance

/-- The upper half-space measure of the zero measure is zero. -/
@[simp] theorem upperHalfSpaceMeasure_zero : (0 : Measure X).upperHalfSpaceMeasure = 0 := by
  simp [upperHalfSpaceMeasure_def]

/-- Monotonicity of `MeasureTheory.Measure.upperHalfSpaceMeasure` in the base measure. -/
@[gcongr] theorem upperHalfSpaceMeasure_mono {μ ν : Measure X} (h : μ ≤ ν) :
    μ.upperHalfSpaceMeasure ≤ ν.upperHalfSpaceMeasure := prod_mono h le_rfl

/-- Evaluation of `MeasureTheory.Measure.upperHalfSpaceMeasure` on a product set `s ×ˢ t`. -/
@[simp] theorem upperHalfSpaceMeasure_prod (μ : Measure X) (s : Set X) (t : Set ℝ) :
    μ.upperHalfSpaceMeasure (s ×ˢ t) = μ s * multHaar t := prod_prod s t

/-- `MeasureTheory.Measure.upperHalfSpaceMeasure` gives zero mass to `{p | p.2 ≤ 0}`. -/
@[simp] theorem upperHalfSpaceMeasure_snd_nonpos (μ : Measure X) :
    μ.upperHalfSpaceMeasure {p : X × ℝ | p.2 ≤ 0} = 0 :=
  quasiMeasurePreserving_snd.preimage_null multHaar_Iic_zero

/-- `μ.upperHalfSpaceMeasure`-almost every point of `X × ℝ` has positive height. -/
theorem ae_snd_pos_upperHalfSpaceMeasure (μ : Measure X) :
    ∀ᵐ p ∂μ.upperHalfSpaceMeasure, 0 < p.2 :=
  quasiMeasurePreserving_snd.ae ae_pos_multHaar

/-- Measure of a horizontal strip `s ×ˢ Ioo a b` under
`MeasureTheory.Measure.upperHalfSpaceMeasure` for `0 < a` and `0 < b` (zero when `b ≤ a`). -/
theorem upperHalfSpaceMeasure_prod_Ioo (μ : Measure X) (s : Set X) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    μ.upperHalfSpaceMeasure (s ×ˢ Ioo a b) = μ s * ENNReal.ofReal (Real.log b - Real.log a) := by
  rw [upperHalfSpaceMeasure_prod, multHaar_Ioo ha hb]

/-- Measure of a horizontal strip `s ×ˢ Ioo a (c * a)` under
`MeasureTheory.Measure.upperHalfSpaceMeasure` for `0 < a` and `0 < c`: it does not depend on the
height `a`. -/
theorem upperHalfSpaceMeasure_prod_Ioo_mul (μ : Measure X) (s : Set X) {a c : ℝ}
    (ha : 0 < a) (hc : 0 < c) :
    μ.upperHalfSpaceMeasure (s ×ˢ Ioo a (c * a)) = μ s * ENNReal.ofReal (Real.log c) := by
  rw [upperHalfSpaceMeasure_prod_Ioo μ s ha (mul_pos hc ha), Real.log_mul hc.ne' ha.ne',
    add_sub_cancel_right]

/-- Tonelli formula for `MeasureTheory.Measure.upperHalfSpaceMeasure` on an a.e. measurable
function. -/
theorem lintegral_upperHalfSpaceMeasure {μ : Measure X}
    {f : X × ℝ → ℝ≥0∞} (hf : AEMeasurable f μ.upperHalfSpaceMeasure) :
    ∫⁻ p, f p ∂μ.upperHalfSpaceMeasure =
      ∫⁻ y, (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal t⁻¹ * f (y, t)) ∂μ := by
  rw [upperHalfSpaceMeasure_def, lintegral_prod _ hf]
  simp_rw [lintegral_multHaar_eq_setLIntegral]

/-- `MeasureTheory.Measure.upperHalfSpaceMeasure` expressed as a density with respect to
`μ.prod volume`. -/
theorem upperHalfSpaceMeasure_eq_withDensity (μ : Measure X) :
    μ.upperHalfSpaceMeasure = (μ.prod volume).withDensity
      ({p : X × ℝ | 0 < p.2}.indicator fun p => (ENNReal.ofReal p.2)⁻¹) := by
  have hmeas : Measurable ((Ioi (0 : ℝ)).indicator fun t : ℝ => (ENNReal.ofReal t)⁻¹) :=
    ENNReal.measurable_ofReal.inv.indicator measurableSet_Ioi
  rw [upperHalfSpaceMeasure_def, multHaar_eq_withDensity_indicator, prod_withDensity_right hmeas]
  exact congrArg _ (funext fun p => Set.indicator_eq_indicator Iff.rfl rfl)

/-- Single-integral formula for `MeasureTheory.Measure.upperHalfSpaceMeasure` against
`μ.prod volume`. -/
theorem lintegral_upperHalfSpaceMeasure_eq_setLIntegral (μ : Measure X)
    (f : X × ℝ → ℝ≥0∞) :
    ∫⁻ p, f p ∂μ.upperHalfSpaceMeasure =
      ∫⁻ p in {p : X × ℝ | 0 < p.2}, f p / ENNReal.ofReal p.2 ∂μ.prod volume := by
  have hs : MeasurableSet {p : X × ℝ | 0 < p.2} := measurableSet_lt measurable_const measurable_snd
  have hmeas : Measurable ({p : X × ℝ | 0 < p.2}.indicator fun p => (ENNReal.ofReal p.2)⁻¹) :=
    (ENNReal.measurable_ofReal.comp measurable_snd).inv.indicator hs
  rw [upperHalfSpaceMeasure_eq_withDensity,
    lintegral_withDensity_eq_lintegral_mul_non_measurable _ hmeas (ae_of_all _ fun p => by
      by_cases hp : 0 < p.2 <;> simp [hp, ENNReal.inv_lt_top, ENNReal.ofReal_pos.mpr]),
    ← lintegral_indicator hs]
  refine lintegral_congr fun p => ?_
  simp [Set.indicator_mul_right, div_eq_mul_inv, mul_comm]

end UpperHalfSpaceMeasure

section SquareFunctionMeasure
variable {X E : Type*} [MeasurableSpace X] [ENorm E]

/-- The square-function measure `‖F p‖ₑ² dμ(y) dt / t` on `X × ℝ`. -/
noncomputable def squareFunctionMeasure (μ : Measure X) (F : X × ℝ → E) : Measure (X × ℝ) :=
  μ.upperHalfSpaceMeasure.withDensity (fun p => ‖F p‖ₑ ^ 2)

/-- Unfolding lemma for `MeasureTheory.Measure.squareFunctionMeasure`. -/
theorem squareFunctionMeasure_def (μ : Measure X) (F : X × ℝ → E) :
    μ.squareFunctionMeasure F =
      μ.upperHalfSpaceMeasure.withDensity (fun p => ‖F p‖ₑ ^ 2) := (rfl)

instance {μ : Measure X} [SFinite μ] {F : X × ℝ → E} : SFinite (μ.squareFunctionMeasure F) := by
  rw [squareFunctionMeasure_def]; infer_instance

/-- Evaluation of `MeasureTheory.Measure.squareFunctionMeasure` on a null-measurable set. -/
theorem squareFunctionMeasure_apply (μ : Measure X) (F : X × ℝ → E) {s : Set (X × ℝ)}
    (hs : NullMeasurableSet s μ.upperHalfSpaceMeasure) :
    μ.squareFunctionMeasure F s = ∫⁻ p in s, ‖F p‖ₑ ^ 2 ∂μ.upperHalfSpaceMeasure :=
  withDensity_apply₀ _ hs

/-- The square-function measure with respect to the zero base measure is zero. -/
@[simp] theorem squareFunctionMeasure_zero_left (F : X × ℝ → E) :
    (0 : Measure X).squareFunctionMeasure F = 0 := by simp [squareFunctionMeasure_def]

/-- The square-function measure of the zero function is zero. -/
@[simp] theorem squareFunctionMeasure_zero {E' : Type*} [TopologicalSpace E']
    [ESeminormedAddMonoid E'] (μ : Measure X) : μ.squareFunctionMeasure (0 : X × ℝ → E') = 0 := by
  simp [squareFunctionMeasure_def]

/-- Monotonicity of `MeasureTheory.Measure.squareFunctionMeasure` under a.e. extended-norm
bounds. -/
theorem squareFunctionMeasure_mono {E' : Type*} [ENorm E'] (μ : Measure X)
    {F : X × ℝ → E} {G : X × ℝ → E'}
    (h : (fun p => ‖F p‖ₑ) ≤ᵐ[μ.upperHalfSpaceMeasure] fun p => ‖G p‖ₑ) :
    μ.squareFunctionMeasure F ≤ μ.squareFunctionMeasure G :=
  withDensity_mono (h.mono fun _ hp => pow_le_pow_left hp 2)

/-- The square-function measure scales by `‖c‖ₑ²` under a scalar `c` of finite extended norm. -/
theorem squareFunctionMeasure_const_smul {R : Type*} [ENorm R] [SMul R E] [ENormSMulClass R E]
    (μ : Measure X) {c : R} (hc : ‖c‖ₑ ≠ ∞) (F : X × ℝ → E) :
    μ.squareFunctionMeasure (c • F) = ‖c‖ₑ ^ 2 • μ.squareFunctionMeasure F := by
  have h : (fun p => ‖(c • F) p‖ₑ ^ 2) = (‖c‖ₑ ^ 2) • fun p => ‖F p‖ₑ ^ 2 := by
    ext p
    simp [eNorm_smul, mul_pow]
  rw [squareFunctionMeasure_def, h, withDensity_smul' _ _ (ENNReal.pow_ne_top hc),
    squareFunctionMeasure_def]

/-- **Minkowski's inequality** for the square-function measure of a set `s`, measurable or not:
the square root of `μ.squareFunctionMeasure (F + G) s` is at most the sum of those for `F` and `G`.
Only the extended norm of `G` needs to be a.e. measurable. -/
theorem squareFunctionMeasure_add_rpow_le {E' : Type*} [TopologicalSpace E']
    [ESeminormedAddMonoid E'] (μ : Measure X) (F : X × ℝ → E') {G : X × ℝ → E'}
    (hG : AEMeasurable (fun p => ‖G p‖ₑ) μ.upperHalfSpaceMeasure) (s : Set (X × ℝ)) :
    μ.squareFunctionMeasure (F + G) s ^ (1 / 2 : ℝ) ≤
      μ.squareFunctionMeasure F s ^ (1 / 2 : ℝ) + μ.squareFunctionMeasure G s ^ (1 / 2 : ℝ) := by
  -- As `s` need not be measurable, integrate over a measurable set `t ⊇ s` that has the same
  -- measure as `s` for both `F` and `G`.
  obtain ⟨t, hst, ht, hFt, hGt⟩ :=
    exists_measurable_superset₂ (μ.squareFunctionMeasure F) (μ.squareFunctionMeasure G) s
  have hsq (a : ℝ≥0∞) : (a ^ (1 / 2 : ℝ)) ^ 2 = a := by
    rw [← ENNReal.rpow_two, one_div, ENNReal.rpow_inv_rpow two_ne_zero]
  rw [one_div, ENNReal.rpow_inv_le_iff two_pos, ENNReal.rpow_two, ← one_div]
  refine (measure_mono hst).trans ?_
  rw [squareFunctionMeasure_apply _ _ ht.nullMeasurableSet]
  refine (lintegral_mono fun p => pow_le_pow_left (eNorm_add_le (F p) (G p)) 2).trans <|
    lintegral_add_sq_le_of_le hG.restrict ?_ ?_
  · rw [← squareFunctionMeasure_apply _ _ ht.nullMeasurableSet, hFt, hsq]
  · rw [← squareFunctionMeasure_apply _ _ ht.nullMeasurableSet, hGt, hsq]

/-- Congruence of `MeasureTheory.Measure.squareFunctionMeasure` under a.e. equality of extended
norms. -/
theorem squareFunctionMeasure_congr_ae {E' : Type*} [ENorm E'] (μ : Measure X)
    {F : X × ℝ → E} {G : X × ℝ → E'}
    (h : (fun p => ‖F p‖ₑ) =ᵐ[μ.upperHalfSpaceMeasure] fun p => ‖G p‖ₑ) :
    μ.squareFunctionMeasure F = μ.squareFunctionMeasure G :=
  withDensity_congr_ae (h.mono fun _ hp => by simp [hp])

/-- `MeasureTheory.Measure.squareFunctionMeasure` is absolutely continuous with respect to
`MeasureTheory.Measure.upperHalfSpaceMeasure`. -/
theorem squareFunctionMeasure_absolutelyContinuous (μ : Measure X) (F : X × ℝ → E) :
    μ.squareFunctionMeasure F ≪ μ.upperHalfSpaceMeasure :=
  withDensity_absolutelyContinuous _ _

/-- `MeasureTheory.Measure.squareFunctionMeasure` gives zero mass to `{p | p.2 ≤ 0}`. -/
@[simp] theorem squareFunctionMeasure_snd_nonpos (μ : Measure X) (F : X × ℝ → E) :
    μ.squareFunctionMeasure F {p : X × ℝ | p.2 ≤ 0} = 0 :=
  μ.squareFunctionMeasure_absolutelyContinuous F (μ.upperHalfSpaceMeasure_snd_nonpos)

/-- `μ.squareFunctionMeasure F`-almost every point of `X × ℝ` has positive height. -/
theorem ae_snd_pos_squareFunctionMeasure (μ : Measure X) (F : X × ℝ → E) :
    ∀ᵐ p ∂μ.squareFunctionMeasure F, 0 < p.2 :=
  (μ.squareFunctionMeasure_absolutelyContinuous F).ae_le (μ.ae_snd_pos_upperHalfSpaceMeasure)

/-- Lower integral against `MeasureTheory.Measure.squareFunctionMeasure` for
`μ.upperHalfSpaceMeasure`-a.e. measurable `‖F ·‖ₑ` and
`μ.squareFunctionMeasure F`-a.e. measurable `g`. -/
theorem lintegral_squareFunctionMeasure {μ : Measure X} {F : X × ℝ → E}
    (hF : AEMeasurable (fun p => ‖F p‖ₑ) μ.upperHalfSpaceMeasure)
    {g : X × ℝ → ℝ≥0∞} (hg : AEMeasurable g (μ.squareFunctionMeasure F)) :
    ∫⁻ p, g p ∂μ.squareFunctionMeasure F =
      ∫⁻ p, ‖F p‖ₑ ^ 2 * g p ∂μ.upperHalfSpaceMeasure :=
  lintegral_withDensity_eq_lintegral_mul₀' (hF.pow_const 2) hg

end SquareFunctionMeasure
end MeasureTheory.Measure
