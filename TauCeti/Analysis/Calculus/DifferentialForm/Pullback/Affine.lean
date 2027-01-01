/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.DifferentialForm.Pullback.Lp
import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.MeasureTheory.Function.Lp.Translation
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Affine scaling of differential forms

For an invertible affine map `x ↦ B x + b`, the degree of the form contributes a factor
`‖B‖ ^ k` to the pullback bound, and the volume distortion contributes `|det B| ^ (-1/p)`.
The estimate is attained for dilations followed by translations. Both statements hold
on the full inverse image of an arbitrary set and include the essential supremum norm.
-/

public section

open MeasureTheory Module
open scoped ENNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] {k : ℕ}

/-- A dilation followed by translation multiplies every coefficient of the composed
field by the signed `k`th power of the dilation factor. -/
@[simp]
theorem pullbackForm_smul_add [NormedSpace ℝ E] (c : ℝ) (b : E) (u : E → Covector E k) :
    pullbackForm (fun x ↦ c • x + b) u = c ^ k • fun x ↦ u (c • x + b) := by
  ext x v
  have hd : fderiv ℝ (fun x ↦ c • x + b) x = c • ContinuousLinearMap.id ℝ E :=
    (((hasFDerivAt_id x).const_smul c).add_const b).fderiv
  simpa [hd, Function.comp_def] using
    (u (c • x + b)).ofCovector.map_smul_univ (fun _ ↦ c) v

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

/-- The affine pullback bound in the Gram norm, with the reciprocal Jacobian raised
to the power `1/p`. The bound also holds on any subset of the preimage. -/
theorem _root_.ContinuousLinearEquiv.eLpNorm_pullbackForm_affine_le
    (B : E ≃L[ℝ] E) (b : E) (u : E → Covector E k)
    (p : ℝ≥0∞) {s t : Set E} (hst : Set.MapsTo (fun x ↦ B x + b) s t) :
    eLpNorm (pullbackForm (fun x ↦ B x + b) u) p (μ.restrict s) ≤
      ENNReal.ofReal (‖(B : E →L[ℝ] E)‖ ^ k) *
        (ENNReal.ofReal |(B : E →ₗ[ℝ] E).det⁻¹| ^ (1 / p).toReal * eLpNorm u p (μ.restrict t)) := by
  have he : MeasurableEmbedding (fun x ↦ B x + b) :=
    (measurableEmbedding_addRight b).comp B.toHomeomorph.measurableEmbedding
  refine eLpNorm_pullbackForm_le (K := ‖(B : E →L[ℝ] E)‖₊) he.measurable.aemeasurable ?_ ?_ p
  · refine (Measure.map_mono_of_aemeasurable (Measure.restrict_mono_set μ hst.subset_preimage)
      he.measurable.aemeasurable).trans ?_
    have hmap : μ.map (fun x ↦ B x + b) = ENNReal.ofReal |(B : E →ₗ[ℝ] E).det⁻¹| • μ := by
      simpa only [add_comm b] using μ.map_affine_addHaar_eq_smul B b
    rw [← he.restrict_map, hmap, Measure.restrict_smul]
  · exact .of_forall fun x ↦ by simp [(B.hasFDerivAt.add_const b).fderiv]

/-- Exact scaling of a `k`-form under dilation and translation on the whole preimage.
The exponent is `k - dim E / p`, with the second term zero for `p = ∞`. -/
theorem eLpNorm_pullbackForm_smul_add {c : ℝ} (hc : c ≠ 0) (b : E) (u : E → Covector E k)
    (p : ℝ≥0∞) (s : Set E) :
    eLpNorm (pullbackForm (fun x ↦ c • x + b) u) p
        (μ.restrict ((fun x ↦ c • x + b) ⁻¹' s)) =
      ENNReal.ofReal (|c| ^ ((k : ℝ) - finrank ℝ E / p.toReal)) * eLpNorm u p (μ.restrict s) := by
  have hs := μ.eLpNorm_comp_smul_restrict_preimage (fun y ↦ u (y + b)) hc p ((· + b) ⁻¹' s)
  rw [eLpNorm_comp_add_right_restrict_preimage, ← Set.preimage_comp, Function.comp_def] at hs
  rw [pullbackForm_smul_add, eLpNorm_const_smul, hs]
  rw [Real.rpow_sub (abs_pos.mpr hc), Real.rpow_natCast, div_eq_mul_inv (|c| ^ k),
    ENNReal.ofReal_mul (by positivity)]
  simp [Real.eNorm_eq_ofReal_abs, mul_assoc]

end TauCeti
