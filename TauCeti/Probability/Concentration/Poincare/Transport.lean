/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Concentration.Poincare.LogSobolev

/-!
# Transport of Poincaré and log-Sobolev inequalities along linear maps and translations

The Poincaré inequality `MeasureTheory.Measure.PoincareInequality μ C` and the logarithmic
Sobolev inequality `MeasureTheory.Measure.LogSobolevInequality μ C` are invariant, with the same
constant `C`, under pushing `μ` forward along a real linear isometry equivalence or along a
translation. Both maps are smooth measurable embeddings that preserve the operator norm of the
derivative of every test function, so variance, entropy, the integrability conditions on test
functions and the gradient energy are transported unchanged.

These two invariances need no hypothesis on `μ` or `C`: the canonical predicates do not contain
probability or nonnegativity of the constant. The zero-dimensional case needs no special
treatment, since precomposition with a linear isometry equivalence preserves operator norms in
every dimension.

Along a general continuous linear map `L`, a Poincaré or log-Sobolev inequality with a
nonnegative constant `C` is pushed forward with the constant `‖L‖² C`. The derivative of `f ∘ L`
at `x` is `(fderiv f (L x)).comp L`, whose norm is at most `‖L‖ ‖fderiv f (L x)‖`, so the
derivative energy of `f ∘ L` is at most `‖L‖²` times that of `f`; the hypothesis `0 ≤ C` is used
to multiply this energy bound by `C`.

## Main results

* `MeasureTheory.Measure.poincareInequality_map_linearIsometryEquiv_iff`: for `e : E ≃ₗᵢ[ℝ] F`,
  `μ.map e` satisfies the Poincaré inequality with constant `C` iff `μ` does.
* `MeasureTheory.Measure.poincareInequality_map_add_right_iff`: for `a : E`, `μ.map (· + a)`
  satisfies the Poincaré inequality with constant `C` iff `μ` does.
* `MeasureTheory.Measure.logSobolevInequality_map_linearIsometryEquiv_iff` and
  `MeasureTheory.Measure.logSobolevInequality_map_add_right_iff`: the same two invariances for
  the logarithmic Sobolev inequality.
* `MeasureTheory.Measure.PoincareInequality.map_continuousLinearMap` and
  `MeasureTheory.Measure.LogSobolevInequality.map_continuousLinearMap`: along a continuous linear
  map `L`, a nonnegative Poincaré or log-Sobolev constant `C` becomes `‖L‖² C`.

## References

* The transport interface is adapted from the
  [KLS formalization](https://github.com/human-ai-mathematics/kls-lean/blob/65810c73f9dd7945fc646ab484cb19d673f5291d/formalization/FunctionalInequalities/Poincare/SmoothTest/Transport.lean).
-/

public section

open MeasureTheory ProbabilityTheory

open scoped ContDiff

namespace MeasureTheory.Measure

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
  {μ : Measure E} {C : ℝ}

/-- Push a Poincaré inequality forward along a smooth measurable embedding that preserves the
operator norm of the derivative of every test function. -/
private theorem PoincareInequality.map_of_norm_fderiv_comp (h : PoincareInequality μ C)
    {φ : E → F} (hφ : MeasurableEmbedding φ) (hφs : ContDiff ℝ ∞ φ)
    (hφd : ∀ (f : F → ℝ) (x : E), ‖fderiv ℝ (fun y ↦ f (φ y)) x‖ = ‖fderiv ℝ f (φ x)‖) :
    PoincareInequality (μ.map φ) C := by
  rw [PoincareInequality_def]
  intro f hf hfL hdf
  have hg : ContDiff ℝ ∞ (fun x ↦ f (φ x)) := hf.comp hφs
  have hgL : MemLp (fun x ↦ f (φ x)) 2 μ := hφ.memLp_map_measure_iff.1 hfL
  have hdg : MemLp (fun x ↦ ‖fderiv ℝ (fun y ↦ f (φ y)) x‖) 2 μ := by
    simp only [hφd]
    exact hφ.memLp_map_measure_iff.1 hdf
  rw [variance_map hfL.aemeasurable hφ.measurable.aemeasurable, hφ.integral_map]
  calc _ ≤ C * ∫ x, ‖fderiv ℝ (fun y ↦ f (φ y)) x‖ ^ 2 ∂μ := h.apply _ hg hgL hdg
    _ = C * ∫ x, ‖fderiv ℝ f (φ x)‖ ^ 2 ∂μ := by simp only [hφd]

section LinearIsometryEquiv

variable [BorelSpace E] [BorelSpace F]

/-- Pushing a measure forward along a linear isometry equivalence preserves the Poincaré
inequality with the same constant. -/
theorem PoincareInequality.map_linearIsometryEquiv (h : PoincareInequality μ C)
    (e : E ≃ₗᵢ[ℝ] F) : PoincareInequality (μ.map e) C :=
  h.map_of_norm_fderiv_comp e.toHomeomorph.measurableEmbedding e.contDiff fun f x ↦ by
    have := e.toContinuousLinearEquiv.comp_right_fderiv (𝕜 := ℝ) (f := f) (x := x)
    simp only [Function.comp_def, LinearIsometryEquiv.coe_toContinuousLinearEquiv] at this
    rw [this]
    exact ContinuousLinearMap.opNorm_comp_linearIsometryEquiv _ e

/-- The Poincaré inequality with constant `C` is invariant under pushing the measure forward
along a linear isometry equivalence. -/
@[simp]
theorem poincareInequality_map_linearIsometryEquiv_iff (e : E ≃ₗᵢ[ℝ] F) :
    PoincareInequality (μ.map e) C ↔ PoincareInequality μ C := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_linearIsometryEquiv e⟩
  have := h.map_linearIsometryEquiv e.symm
  rwa [Measure.map_map e.symm.continuous.measurable e.continuous.measurable,
    LinearIsometryEquiv.symm_comp_self, Measure.map_id] at this

/-- The derivative energy bound along a continuous linear map `L`: if the derivative norm of a
smooth `f` is square integrable under `μ.map L`, then so is the derivative norm of `f ∘ L` under
`μ`, and the derivative energy of `f ∘ L` is at most `‖L‖²` times that of `f`. -/
private theorem memLp_norm_fderiv_comp_continuousLinearMap {f : F → ℝ} (hf : ContDiff ℝ ∞ f)
    (L : E →L[ℝ] F) (hdf : MemLp (fun y ↦ ‖fderiv ℝ f y‖) 2 (μ.map L)) :
    MemLp (fun x ↦ ‖fderiv ℝ (fun y ↦ f (L y)) x‖) 2 μ ∧
      ∫ x, ‖fderiv ℝ (fun y ↦ f (L y)) x‖ ^ 2 ∂μ ≤
        ‖L‖ ^ 2 * ∫ y, ‖fderiv ℝ f y‖ ^ 2 ∂μ.map L := by
  have hm : MeasurePreserving L μ (μ.map L) := ⟨L.continuous.measurable, rfl⟩
  have hderiv (x : E) : ‖fderiv ℝ (fun y ↦ f (L y)) x‖ ≤ ‖L‖ * ‖fderiv ℝ f (L x)‖ := by
    have hcomp : fderiv ℝ (fun y ↦ f (L y)) x = (fderiv ℝ f (L x)).comp L :=
      ((hf.differentiable (by simp) (L x)).hasFDerivAt.comp x L.hasFDerivAt).fderiv
    rw [hcomp, mul_comm]
    exact ContinuousLinearMap.opNorm_comp_le _ _
  have hdfL : MemLp (fun x ↦ ‖fderiv ℝ f (L x)‖) 2 μ := hdf.comp_measurePreserving hm
  have hdg : MemLp (fun x ↦ ‖fderiv ℝ (fun y ↦ f (L y)) x‖) 2 μ :=
    (hdfL.const_mul ‖L‖).mono'
      ((hf.comp L.contDiff).continuous_fderiv (by simp)).norm.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by simpa only [norm_norm] using hderiv x)
  have hfd : Continuous fun y ↦ ‖fderiv ℝ f y‖ ^ 2 :=
    (hf.continuous_fderiv (by simp)).norm.pow 2
  refine ⟨hdg, ?_⟩
  rw [integral_map hm.measurable.aemeasurable hfd.aestronglyMeasurable, ← integral_const_mul]
  refine integral_mono hdg.integrable_sq (hdfL.integrable_sq.const_mul _) fun x ↦ ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hderiv x) 2

/-- If `μ` satisfies the Poincaré inequality with a nonnegative constant `C`, then its image under
a continuous linear map `L` satisfies it with the constant `‖L‖² C`. -/
theorem PoincareInequality.map_continuousLinearMap (h : PoincareInequality μ C)
    (hC : 0 ≤ C) (L : E →L[ℝ] F) : PoincareInequality (μ.map L) (‖L‖ ^ 2 * C) := by
  rw [PoincareInequality_def]
  intro f hf hfL hdf
  have hm : MeasurePreserving L μ (μ.map L) := ⟨L.continuous.measurable, rfl⟩
  obtain ⟨hdg, henergy⟩ := memLp_norm_fderiv_comp_continuousLinearMap hf L hdf
  rw [variance_map hfL.aemeasurable hm.measurable.aemeasurable]
  calc _ ≤ C * ∫ x, ‖fderiv ℝ (fun y ↦ f (L y)) x‖ ^ 2 ∂μ :=
        h.apply _ (hf.comp L.contDiff) (hfL.comp_measurePreserving hm) hdg
    _ ≤ C * (‖L‖ ^ 2 * ∫ y, ‖fderiv ℝ f y‖ ^ 2 ∂μ.map L) :=
        mul_le_mul_of_nonneg_left henergy hC
    _ = ‖L‖ ^ 2 * C * ∫ y, ‖fderiv ℝ f y‖ ^ 2 ∂μ.map L := by ring

end LinearIsometryEquiv

section Translation

variable [BorelSpace E]

/-- Translating a measure preserves the Poincaré inequality with the same constant. -/
theorem PoincareInequality.map_add_right (h : PoincareInequality μ C) (a : E) :
    PoincareInequality (μ.map (· + a)) C :=
  h.map_of_norm_fderiv_comp (Homeomorph.addRight a).measurableEmbedding
    (contDiff_id.add contDiff_const) fun f x ↦ by rw [fderiv_comp_add_right]

/-- The Poincaré inequality with constant `C` is invariant under translating the measure. -/
@[simp]
theorem poincareInequality_map_add_right_iff (a : E) :
    PoincareInequality (μ.map (· + a)) C ↔ PoincareInequality μ C := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_add_right a⟩
  have h' := h.map_add_right (-a)
  have hcancel : ((· + -a) ∘ (· + a) : E → E) = id :=
    funext fun x ↦ add_neg_cancel_right x a
  rwa [Measure.map_map (measurable_add_const _) (measurable_add_const _),
    hcancel, Measure.map_id] at h'

end Translation

/-- Push a logarithmic Sobolev inequality forward along a smooth measurable embedding that
preserves the operator norm of the derivative of every test function. -/
private theorem LogSobolevInequality.map_of_norm_fderiv_comp (h : LogSobolevInequality μ C)
    {φ : E → F} (hφ : MeasurableEmbedding φ) (hφs : ContDiff ℝ ∞ φ)
    (hφd : ∀ (f : F → ℝ) (x : E), ‖fderiv ℝ (fun y ↦ f (φ y)) x‖ = ‖fderiv ℝ f (φ x)‖) :
    LogSobolevInequality (μ.map φ) C := by
  rw [LogSobolevInequality_def]
  intro f hf hdf hf2 hf2log
  have hdg : MemLp (fun x ↦ ‖fderiv ℝ (fun y ↦ f (φ y)) x‖) 2 μ := by
    simp only [hφd]
    exact hφ.memLp_map_measure_iff.1 hdf
  rw [entropy_map hφ, hφ.integral_map]
  calc _ ≤ 2 * C * ∫ x, ‖fderiv ℝ (fun y ↦ f (φ y)) x‖ ^ 2 ∂μ :=
        h.apply _ (hf.comp hφs) hdg (hφ.integrable_map_iff.1 hf2)
          (hφ.integrable_map_iff.1 hf2log)
    _ = 2 * C * ∫ x, ‖fderiv ℝ f (φ x)‖ ^ 2 ∂μ := by simp only [hφd]

section LinearIsometryEquiv

variable [BorelSpace E] [BorelSpace F]

/-- Pushing a measure forward along a linear isometry equivalence preserves the logarithmic
Sobolev inequality with the same constant. -/
theorem LogSobolevInequality.map_linearIsometryEquiv (h : LogSobolevInequality μ C)
    (e : E ≃ₗᵢ[ℝ] F) : LogSobolevInequality (μ.map e) C :=
  h.map_of_norm_fderiv_comp e.toHomeomorph.measurableEmbedding e.contDiff fun f x ↦ by
    have := e.toContinuousLinearEquiv.comp_right_fderiv (𝕜 := ℝ) (f := f) (x := x)
    simp only [Function.comp_def, LinearIsometryEquiv.coe_toContinuousLinearEquiv] at this
    rw [this]
    exact ContinuousLinearMap.opNorm_comp_linearIsometryEquiv _ e

/-- The logarithmic Sobolev inequality with constant `C` is invariant under pushing the measure
forward along a linear isometry equivalence. -/
@[simp]
theorem logSobolevInequality_map_linearIsometryEquiv_iff (e : E ≃ₗᵢ[ℝ] F) :
    LogSobolevInequality (μ.map e) C ↔ LogSobolevInequality μ C := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_linearIsometryEquiv e⟩
  have := h.map_linearIsometryEquiv e.symm
  rwa [Measure.map_map e.symm.continuous.measurable e.continuous.measurable,
    LinearIsometryEquiv.symm_comp_self, Measure.map_id] at this

/-- If `μ` satisfies the logarithmic Sobolev inequality with a nonnegative constant `C`, then its
image under a continuous linear map `L` satisfies it with the constant `‖L‖² C`. -/
theorem LogSobolevInequality.map_continuousLinearMap (h : LogSobolevInequality μ C)
    (hC : 0 ≤ C) (L : E →L[ℝ] F) : LogSobolevInequality (μ.map L) (‖L‖ ^ 2 * C) := by
  rw [LogSobolevInequality_def]
  intro f hf hdf hf2 hf2log
  have hm : MeasurePreserving L μ (μ.map L) := ⟨L.continuous.measurable, rfl⟩
  obtain ⟨hdg, henergy⟩ := memLp_norm_fderiv_comp_continuousLinearMap hf L hdf
  rw [← hm.entropy_comp (g := fun y ↦ f y ^ 2) (hf.continuous.pow 2).aemeasurable]
  calc _ ≤ 2 * C * ∫ x, ‖fderiv ℝ (fun y ↦ f (L y)) x‖ ^ 2 ∂μ :=
        h.apply _ (hf.comp L.contDiff) hdg (hm.integrable_comp_of_integrable hf2)
          (hm.integrable_comp_of_integrable hf2log)
    _ ≤ 2 * C * (‖L‖ ^ 2 * ∫ y, ‖fderiv ℝ f y‖ ^ 2 ∂μ.map L) :=
        mul_le_mul_of_nonneg_left henergy (by positivity)
    _ = 2 * (‖L‖ ^ 2 * C) * ∫ y, ‖fderiv ℝ f y‖ ^ 2 ∂μ.map L := by ring

end LinearIsometryEquiv

section Translation

variable [BorelSpace E]

/-- Translating a measure preserves the logarithmic Sobolev inequality with the same
constant. -/
theorem LogSobolevInequality.map_add_right (h : LogSobolevInequality μ C) (a : E) :
    LogSobolevInequality (μ.map (· + a)) C :=
  h.map_of_norm_fderiv_comp (Homeomorph.addRight a).measurableEmbedding
    (contDiff_id.add contDiff_const) fun f x ↦ by rw [fderiv_comp_add_right]

/-- The logarithmic Sobolev inequality with constant `C` is invariant under translating the
measure. -/
@[simp]
theorem logSobolevInequality_map_add_right_iff (a : E) :
    LogSobolevInequality (μ.map (· + a)) C ↔ LogSobolevInequality μ C := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_add_right a⟩
  have h' := h.map_add_right (-a)
  have hcancel : ((· + -a) ∘ (· + a) : E → E) = id :=
    funext fun x ↦ add_neg_cancel_right x a
  rwa [Measure.map_map (measurable_add_const _) (measurable_add_const _),
    hcancel, Measure.map_id] at h'

end Translation

end MeasureTheory.Measure
