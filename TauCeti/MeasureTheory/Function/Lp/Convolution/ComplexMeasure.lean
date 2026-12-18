/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Translation
public import TauCeti.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
import TauCeti.MeasureTheory.Integral.Bochner.Lp
import TauCeti.MeasureTheory.Function.Lp.Basic

/-!
# Convolution by finite complex measures on Bochner Lᵖ

For `1 ≤ p < ∞`, a finite complex measure acts on complex Banach-valued Lᵖ by averaging
translations. Its operator norm is at most its total variation. Almost every spatial point
has a translate integrable against the variation measure, and the pointwise vector-measure
integral represents the resulting Lᵖ class. In particular this formula is independent of the
representative of the input, even when the measure has atoms or is singular.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Sections 5.2–5.3.
-/

public noncomputable section

open MeasureTheory.VectorMeasure ContinuousLinearMap
open scoped ENNReal

namespace MeasureTheory.ComplexMeasure

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  {μ : Measure E} [μ.IsAddHaarMeasure] {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [NormedSpace ℂ F] [CompleteSpace F] in
/-- Translates of an Lᵖ class are integrable against the total variation of every finite
complex measure, for finite `p`. -/
theorem integrable_translateLp [NormedSpace ℝ F] (η : ComplexMeasure E) (hp : p ≠ ∞)
    (f : Lp F p μ) :
    η.Integrable (fun y ↦ μ.translateLp p (-y) f) :=
  Integrable.of_bound
    ((Measure.continuous_translateLp hp f).comp continuous_neg).aestronglyMeasurable
    ‖f‖ (Filter.Eventually.of_forall fun _ ↦ (LinearIsometryEquiv.norm_map _ f).le)

omit [CompleteSpace F] in
private theorem integrable_polar_translateLp (η : ComplexMeasure E) (hp : p ≠ ∞)
    (f : Lp F p μ) :
    Integrable (fun y ↦ scalarRNDeriv η η.variation y • μ.translateLp p (-y) f) η.variation :=
  (integrable_scalarRNDeriv η η.variation).smul_of_top_left <|
    memLp_top_of_bound
      ((Measure.continuous_translateLp hp f).comp continuous_neg).aestronglyMeasurable
      ‖f‖ (Filter.Eventually.of_forall fun _ ↦ (LinearIsometryEquiv.norm_map _ f).le)

omit [CompleteSpace F] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem norm_integral_polar_translateLp_le (η : ComplexMeasure E)
    (f : Lp F p μ) :
    ‖∫ y, scalarRNDeriv η η.variation y • μ.translateLp p (-y) f ∂η.variation‖ ≤
      η.variation.real Set.univ * ‖f‖ := by
  refine (norm_integral_le_of_norm_le (integrable_const ‖f‖) ?_).trans_eq ?_
  · filter_upwards [ae_norm_scalarRNDeriv_variation_eq_one η] with y hy
    rw [norm_smul, LinearIsometryEquiv.norm_map, hy, one_mul]
  · simp [mul_comm]

/-- Convolution by a finite complex measure on Bochner Lᵖ, for `1 ≤ p < ∞`.
It is the integral of `f(· - y)` against the complex measure. -/
def convolutionLp (η : ComplexMeasure E) (μ : Measure E) [μ.IsAddHaarMeasure]
    (hp : p ≠ ∞) : Lp F p μ →L[ℂ] Lp F p μ :=
  LinearMap.mkContinuous
    { toFun f := ∫ y, scalarRNDeriv η η.variation y • μ.translateLp p (-y) f ∂η.variation
      map_add' f g := by
        simp only [_root_.map_add, smul_add]
        exact integral_add (η.integrable_polar_translateLp hp f)
          (η.integrable_polar_translateLp hp g)
      map_smul' c f := by
        have hs (y : E) : μ.translateLp p (-y) (c • f) = c • μ.translateLp p (-y) f := by
          simpa only [smul_compLpL, id_compLpL, smul_apply, id_apply] using
            ((c • ContinuousLinearMap.id ℝ F).compLpL_translateLp (-y) f).symm
        simp only [hs, smul_comm _ c, integral_smul, RingHom.id_apply] }
    (η.variation.real Set.univ) (η.norm_integral_polar_translateLp_le)

omit [CompleteSpace F] in
private theorem convolutionLp_apply_polar (η : ComplexMeasure E) (hp : p ≠ ∞)
    (f : Lp F p μ) :
    η.convolutionLp μ hp f =
      ∫ y, scalarRNDeriv η η.variation y • μ.translateLp p (-y) f ∂η.variation := (rfl)

omit [CompleteSpace F] in
/-- Convolution by a complex measure is its vector-measure integral of translations in Lᵖ. -/
theorem convolutionLp_apply (η : ComplexMeasure E) (hp : p ≠ ∞) (f : Lp F p μ) :
    η.convolutionLp μ hp f =
      ∫ᵛ y, μ.translateLp p (-y) f ∂[(lsmul ℝ ℂ).flip; η] := by
  rw [convolutionLp_apply_polar, integral_eq_integral_scalarRNDeriv η η.variation
    Measure.AbsolutelyContinuous.rfl _ (η.integrable_translateLp hp f)]
  simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply]

omit [CompleteSpace F] in
/-- Young's inequality for convolution by a finite complex measure on Bochner Lᵖ. -/
theorem norm_convolutionLp_le (η : ComplexMeasure E) (hp : p ≠ ∞) :
    ‖η.convolutionLp (F := F) μ hp‖ ≤ η.variation.real Set.univ :=
  LinearMap.mkContinuous_norm_le _ (measureReal_nonneg) _

omit [CompleteSpace F] in
/-- The zero measure gives the zero convolution operator. -/
@[simp] theorem convolutionLp_zero (hp : p ≠ ∞) :
    (0 : ComplexMeasure E).convolutionLp (F := F) μ hp = 0 := by
  apply ContinuousLinearMap.ext
  intro f
  simp [convolutionLp_apply]

omit [CompleteSpace F] in
/-- Convolution is additive in the finite complex measure. -/
theorem convolutionLp_add (η θ : ComplexMeasure E) (hp : p ≠ ∞) :
    (η + θ).convolutionLp (F := F) μ hp = η.convolutionLp μ hp + θ.convolutionLp μ hp := by
  apply ContinuousLinearMap.ext
  intro f
  simp only [add_apply, convolutionLp_apply]
  exact integral_add_vectorMeasure
    (B := (lsmul ℝ ℂ : ℂ →L[ℝ] Lp F p μ →L[ℝ] Lp F p μ).flip)
    (η.integrable_translateLp hp f)
    (θ.integrable_translateLp hp f)

omit [CompleteSpace F] in
/-- Multiplying the measure by a complex scalar multiplies its convolution operator. -/
theorem convolutionLp_smul (η : ComplexMeasure E) (hp : p ≠ ∞) (c : ℂ) :
    (c • η).convolutionLp (F := F) μ hp = c • η.convolutionLp μ hp := by
  apply ContinuousLinearMap.ext
  intro f
  simp only [smul_apply, convolutionLp_apply]
  exact integral_smul_vectorMeasure_of_smul_right
    (B := (lsmul ℝ ℂ : ℂ →L[ℝ] Lp F p μ →L[ℝ] Lp F p μ).flip)
    (by intro a x y; simp [smul_smul]) c _

omit [NormedSpace ℂ F] [CompleteSpace F] in
/-- An arbitrary Lᵖ representative has translates integrable against a finite complex
measure at almost every spatial point, for finite `p`. -/
theorem ae_integrable_comp_sub [NormedSpace ℝ F] (η : ComplexMeasure E) (hp : p ≠ ∞) {f : E → F}
    (hf : MemLp f p μ) : ∀ᵐ x ∂μ, η.Integrable (fun y ↦ f (x - y)) := by
  have hsub : QuasiMeasurePreserving (fun z : E × E ↦ z.2 - z.1) (η.variation.prod μ) μ :=
    QuasiMeasurePreserving.prod_of_right (by fun_prop) (Filter.Eventually.of_forall fun y ↦
      (measurePreserving_sub_right μ y).quasiMeasurePreserving)
  apply (η.integrable_translateLp hp (hf.toLp f)).ae_integrable_of_ae_eq_Lp
    (X := fun y x ↦ f (x - y)) (hf.aestronglyMeasurable.comp_quasiMeasurePreserving hsub)
  exact Filter.Eventually.of_forall fun y ↦ by
    simpa only [sub_eq_add_neg] using hf.coeFn_translateLp_toLp (-y)

/-- The pointwise integral against a finite complex measure represents its convolution
operator on every Lᵖ input, for finite `p`. -/
theorem coeFn_convolutionLp_toLp (η : ComplexMeasure E) (hp : p ≠ ∞) {f : E → F}
    (hf : MemLp f p μ) :
    (η.convolutionLp μ hp (hf.toLp f) : E → F) =ᵐ[μ]
      fun x ↦ ∫ᵛ y, f (x - y) ∂[(lsmul ℝ ℂ).flip; η] := by
  have hsub : QuasiMeasurePreserving (fun z : E × E ↦ z.2 - z.1) (η.variation.prod μ) μ :=
    QuasiMeasurePreserving.prod_of_right (by fun_prop) (Filter.Eventually.of_forall fun y ↦
      (measurePreserving_sub_right μ y).quasiMeasurePreserving)
  have hmeas := (integrable_scalarRNDeriv η η.variation).aestronglyMeasurable.comp_fst.smul
    (hf.aestronglyMeasurable.comp_quasiMeasurePreserving hsub)
  have heq : ∀ᵐ y ∂η.variation,
      ⇑(scalarRNDeriv η η.variation y • μ.translateLp p (-y) (hf.toLp f)) =ᵐ[μ]
        fun x ↦ scalarRNDeriv η η.variation y • f (x - y) :=
    Filter.Eventually.of_forall fun y ↦ by
      filter_upwards [Lp.coeFn_smul (scalarRNDeriv η η.variation y)
        (μ.translateLp p (-y) (hf.toLp f)), hf.coeFn_translateLp_toLp (-y)] with x hx hx'
      simp only [hx, Pi.smul_apply, hx', sub_eq_add_neg]
  rw [convolutionLp_apply_polar]
  have hrep := (η.integrable_polar_translateLp hp (hf.toLp f)).coeFn_integral_Lp
    (X := fun y x ↦ scalarRNDeriv η η.variation y • f (x - y)) hmeas heq
  filter_upwards [hrep, η.ae_integrable_comp_sub hp hf] with x hx hi
  rw [hx, integral_eq_integral_scalarRNDeriv η η.variation
    Measure.AbsolutelyContinuous.rfl _ hi]
  simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply]

/-- The convolution operator is represented by convolution of its chosen input representative. -/
theorem coeFn_convolutionLp (η : ComplexMeasure E) (hp : p ≠ ∞) (f : Lp F p μ) :
    (η.convolutionLp μ hp f : E → F) =ᵐ[μ]
      fun x ↦ ∫ᵛ y, f (x - y) ∂[(lsmul ℝ ℂ).flip; η] := by
  simpa only [Lp.toLp_coeFn] using η.coeFn_convolutionLp_toLp hp (Lp.memLp f)

/-- An Lᵖ class is the convolution output exactly when its representative agrees almost
everywhere with the pointwise integral. -/
theorem convolutionLp_eq_iff (η : ComplexMeasure E) (hp : p ≠ ∞) {f g : Lp F p μ} :
    η.convolutionLp μ hp f = g ↔
      (fun x ↦ ∫ᵛ y, f (x - y) ∂[(lsmul ℝ ℂ).flip; η]) =ᵐ[μ] g :=
  ⟨fun h ↦ h ▸ (η.coeFn_convolutionLp hp f).symm,
    fun h ↦ Lp.ext ((η.coeFn_convolutionLp hp f).trans h)⟩

end MeasureTheory.ComplexMeasure
