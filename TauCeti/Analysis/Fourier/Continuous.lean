/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Fourier.FourierTransform

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# The Fourier integral of an integrable function

On a finite-dimensional real inner-product space, the Fourier transform `𝓕 f` of an integrable
`f` with values in a complex normed space is continuous, and so is the inverse transform `𝓕⁻ f`.
These are Mathlib's `VectorFourier.fourierIntegral_continuous` specialized to the inner-product
pairing and its negation, packaged so that consumers do not repeat the pairing-continuity bridge
at every call site.

This file also records the elementary algebraic and `L¹` properties of the Fourier integral of a
function: it is homogeneous for every function, additive on integrable functions and zero on
non-integrable ones, it and its inverse commute with continuous linear maps applied to the values
of an integrable function, it is self-dual for a bounded bilinear pairing of two integrable
functions, it is bounded from `L¹` to `L^∞` with norm at most one, and `L¹` convergence
of integrable functions makes their Fourier integrals converge uniformly. For a family of functions
depending on a real parameter, the inverse Fourier integral can be differentiated in the parameter
under the integral sign under the usual domination hypothesis.

## Main declarations

* `MeasureTheory.Integrable.continuous_fourier`: `𝓕 f` is continuous for integrable `f`.
* `MeasureTheory.Integrable.continuous_fourierInv`: `𝓕⁻ f` is continuous for integrable `f`.
* `Real.fourier_const_smul`, `Real.fourier_neg`: `𝓕 (c • f) = c • 𝓕 f` and `𝓕 (-f) = -𝓕 f`;
  `Real.fourierInv_const_smul`, `Real.fourierInv_neg`: the same for `𝓕⁻`.
* `Real.fourier_apply_zero`, `Real.fourierInv_apply_zero`: `𝓕 f 0 = ∫ f` and `𝓕⁻ f 0 = ∫ f`.
* `Real.fourier_eq_zero_of_not_integrable`, `Real.fourierInv_eq_zero_of_not_integrable`: the
  Fourier integral and the inverse Fourier integral of a non-integrable function are `0`.
* `Real.enorm_fourierInv_le_lintegral_enorm`: `‖𝓕⁻ f w‖ₑ ≤ ∫⁻ ‖f‖ₑ`, for every `f`.
* `MeasureTheory.Integrable.fourier_add`, `MeasureTheory.Integrable.fourier_sub`: the Fourier
  integral is additive on integrable functions; `MeasureTheory.Integrable.fourierInv_add`,
  `MeasureTheory.Integrable.fourierInv_sub`: so is the inverse Fourier integral.
* `ContinuousLinearMap.fourier_comp`, `ContinuousLinearMap.fourierInv_comp`: `𝓕 (φ ∘ f) = φ ∘ 𝓕 f`
  and `𝓕⁻ (φ ∘ f) = φ ∘ 𝓕⁻ f` for a continuous linear map `φ` and integrable `f`.
* `MeasureTheory.Integrable.fourierChar_smul`: an integrable function times a measurable phase
  `𝐞 (φ ξ)` is integrable.
* `TauCeti.bddBelow_fourier_re_image`: the real part of the Fourier transform is bounded below
  on every set.
* `TauCeti.enorm_fourier_apply_le_eLpNorm_one`, `TauCeti.eLpNorm_fourier_top_le`:
  `‖𝓕 f w‖ₑ ≤ ‖f‖₁` and `‖𝓕 f‖_∞ ≤ ‖f‖₁`; `MeasureTheory.Integrable.memLp_fourier_top`: so the
  Fourier transform of an integrable function is in `L^∞`.
* `ContinuousAt.enorm_sub_fourierInv_apply_le_eLpNorm_sub`: if `u` is continuous at `x` and
  almost everywhere `𝓕⁻ v`, then `‖u x - 𝓕⁻ g x‖ₑ ≤ ‖v - g‖₁`.
* `TauCeti.fourierInv_apply_eq_zero_of_tendsto_eLpNorm_sub`: vanishing at a point of functions
  continuous there passes to the inverse transform of any `L¹` limit of their Fourier data.
* `MeasureTheory.Integrable.integral_bilin_fourier_eq`,
  `MeasureTheory.Integrable.integral_bilin_fourierInv_eq`: the Fourier transform and its inverse
  are self-dual for a bounded bilinear pairing of two integrable functions.
* `MeasureTheory.Integrable.tendstoUniformly_fourier`: if integrable `gᵢ` tend to an integrable
  `f` in `L¹`, then `𝓕 gᵢ` tends to `𝓕 f` uniformly.
* `MeasureTheory.Integrable.tendstoUniformly_fourier_indicator`: if measurable sets `sᵢ`
  eventually contain almost every point, then `𝓕 (sᵢ.indicator f)` tends to `𝓕 f` uniformly.
* `Real.continuous_fourierChar_inner_right`: the phase `ξ ↦ 𝐞 ⟪ξ, x⟫` is continuous.
* `Real.hasDerivAt_fourierInv_of_dominated_loc_of_deriv_le`: differentiation in a real parameter
  under the inverse Fourier integral, for integrands whose parameter derivatives are dominated by
  an integrable function near the base point.
* `Real.tendsto_fourierInv_of_support_subset_closedBall`: pointwise convergence of uniformly
  bounded functions supported in a fixed ball passes to their inverse Fourier integrals.
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal FourierTransform

namespace MeasureTheory.Integrable

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup E] [NormedSpace ℂ E] {f : V → E}

/-- The Fourier transform of an integrable function is continuous. This is Mathlib's
`VectorFourier.fourierIntegral_continuous` specialized to the inner-product pairing. -/
theorem continuous_fourier (hf : Integrable f) : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf

/-- The inverse Fourier transform of an integrable function is continuous. This is Mathlib's
`VectorFourier.fourierIntegral_continuous` specialized to the negated inner-product pairing. -/
theorem continuous_fourierInv (hf : Integrable f) : Continuous (𝓕⁻ f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (-innerSL ℝ).continuous₂ hf

end MeasureTheory.Integrable

namespace Real

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The Fourier integral of a function is homogeneous: `𝓕 (c • f) = c • 𝓕 f`. On functions, `𝓕`
is by definition `VectorFourier.fourierIntegral` for the pairing `innerₗ V`
(`Real.instFourierTransform`), so this is Mathlib's `VectorFourier.fourierIntegral_const_smul`. -/
@[simp]
theorem fourier_const_smul (c : ℂ) (f : V → E) : 𝓕 (c • f) = c • 𝓕 f :=
  VectorFourier.fourierIntegral_const_smul _ _ _ _ _

/-- The inverse Fourier integral of a function is homogeneous: `𝓕⁻ (c • f) = c • 𝓕⁻ f`. On
functions, `𝓕⁻` is by definition `VectorFourier.fourierIntegral` for the pairing `-innerₗ V`
(`Real.instFourierTransformInv`), so this is again Mathlib's
`VectorFourier.fourierIntegral_const_smul`. -/
@[simp]
theorem fourierInv_const_smul (c : ℂ) (f : V → E) : 𝓕⁻ (c • f) = c • 𝓕⁻ f :=
  VectorFourier.fourierIntegral_const_smul _ _ _ _ _

/-- The Fourier integral of `-f` is `-𝓕 f`. -/
@[simp]
theorem fourier_neg (f : V → E) : 𝓕 (-f) = -𝓕 f := by
  simpa only [neg_one_smul] using fourier_const_smul (-1) f

/-- The inverse Fourier integral of `-f` is `-𝓕⁻ f`. -/
@[simp]
theorem fourierInv_neg (f : V → E) : 𝓕⁻ (-f) = -𝓕⁻ f := by
  simpa only [neg_one_smul] using fourierInv_const_smul (-1) f

/-- The Fourier integral of a function at the frequency `0` is its integral. -/
@[simp]
theorem fourier_apply_zero (f : V → E) : 𝓕 f 0 = ∫ v, f v := by
  simp only [fourier_eq, inner_zero_right, neg_zero, AddChar.map_zero_eq_one, one_smul]

/-- The inverse Fourier integral of a function at the point `0` is its integral. -/
@[simp]
theorem fourierInv_apply_zero (f : V → E) : 𝓕⁻ f 0 = ∫ v, f v := by
  simp only [fourierInv_eq, inner_zero_right, AddChar.map_zero_eq_one, one_smul]

/-- The Fourier integral of a function that is not integrable vanishes: its integrand
`v ↦ 𝐞 (-⟪v, w⟫) • f v` is not integrable either, and the Bochner integral of a non-integrable
function is `0` by convention. -/
theorem fourier_eq_zero_of_not_integrable {f : V → E} (hf : ¬Integrable f) : 𝓕 f = 0 := by
  ext w
  rw [fourier_eq, Pi.zero_apply]
  exact integral_undef ((fourierIntegral_convergent_iff w).not.mpr hf)

/-- The inverse Fourier integral of a function that is not integrable vanishes, since
`𝓕⁻ f w = 𝓕 f (-w)`. -/
theorem fourierInv_eq_zero_of_not_integrable {f : V → E} (hf : ¬Integrable f) : 𝓕⁻ f = 0 := by
  ext w
  rw [fourierInv_eq_fourier_neg, fourier_eq_zero_of_not_integrable hf, Pi.zero_apply,
    Pi.zero_apply]

/-- Every value of the inverse Fourier integral is bounded by the lower integral of the norm:
`‖𝓕⁻ f w‖ₑ ≤ ∫⁻ v, ‖f v‖ₑ`. No measurability or integrability of `f` is assumed. -/
theorem enorm_fourierInv_le_lintegral_enorm (f : V → E) (w : V) :
    ‖𝓕⁻ f w‖ₑ ≤ ∫⁻ v, ‖f v‖ₑ := by
  rw [fourierInv_eq]
  refine (eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr fun v => ?_)
  simp only [Circle.eNorm_smul]

end Real

namespace MeasureTheory.Integrable

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : V → E}

/-- The Fourier integral is additive on integrable functions. -/
theorem fourier_add (hf : Integrable f) (hg : Integrable g) : 𝓕 (f + g) = 𝓕 f + 𝓕 g :=
  VectorFourier.fourierIntegral_add (L := innerₗ V) Real.continuous_fourierChar continuous_inner
    hf hg

/-- The inverse Fourier integral is additive on integrable functions. -/
theorem fourierInv_add (hf : Integrable f) (hg : Integrable g) : 𝓕⁻ (f + g) = 𝓕⁻ f + 𝓕⁻ g :=
  VectorFourier.fourierIntegral_add (L := -innerₗ V) Real.continuous_fourierChar
    continuous_inner.neg hf hg

/-- An integrable function times a measurable phase `𝐞 (φ x)` is integrable, since the phase has
norm one. -/
theorem fourierChar_smul {α : Type*} [MeasurableSpace α] {μ : Measure α} {a : α → E}
    {φ : α → ℝ} (ha : Integrable a μ) (hφ : AEMeasurable φ μ) :
    Integrable (fun x ↦ 𝐞 (φ x) • a x) μ :=
  ha.mono ((Real.continuous_fourierChar.comp_aestronglyMeasurable
    hφ.aestronglyMeasurable).smul ha.aestronglyMeasurable) (ae_of_all _ fun x ↦ by simp)

/-- The Fourier integral of a difference of integrable functions is the difference of their
Fourier integrals. -/
theorem fourier_sub (hf : Integrable f) (hg : Integrable g) : 𝓕 (f - g) = 𝓕 f - 𝓕 g := by
  rw [sub_eq_add_neg, hf.fourier_add hg.neg, Real.fourier_neg, ← sub_eq_add_neg]

/-- The inverse Fourier integral of a difference of integrable functions is the difference of
their inverse Fourier integrals. -/
theorem fourierInv_sub (hf : Integrable f) (hg : Integrable g) : 𝓕⁻ (f - g) = 𝓕⁻ f - 𝓕⁻ g := by
  rw [sub_eq_add_neg, hf.fourierInv_add hg.neg, Real.fourierInv_neg, ← sub_eq_add_neg]

/-- The Fourier integral commutes with a continuous linear map applied to the values of an
integrable function: the Fourier transform of `x ↦ φ (f x)` is `ξ ↦ φ (𝓕 f ξ)`. -/
theorem _root_.ContinuousLinearMap.fourier_comp {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [CompleteSpace E] [CompleteSpace F] (φ : E →L[ℂ] F) (hf : Integrable f)
    (ξ : V) : 𝓕 (fun x ↦ φ (f x)) ξ = φ (𝓕 f ξ) := by
  rw [Real.fourier_eq, Real.fourier_eq,
    ← φ.integral_comp_comm (hf.fourierChar_smul (by fun_prop))]
  simp only [Circle.smul_def, map_smul]

/-- The inverse Fourier integral commutes with a continuous linear map applied to the values of
an integrable function: the inverse Fourier transform of `x ↦ φ (f x)` is `ξ ↦ φ (𝓕⁻ f ξ)`. -/
theorem _root_.ContinuousLinearMap.fourierInv_comp {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [CompleteSpace E] [CompleteSpace F] (φ : E →L[ℂ] F) (hf : Integrable f)
    (ξ : V) : 𝓕⁻ (fun x ↦ φ (f x)) ξ = φ (𝓕⁻ f ξ) := by
  rw [Real.fourierInv_eq_fourier_neg, Real.fourierInv_eq_fourier_neg, φ.fourier_comp hf]

/-- If integrable functions `gᵢ` tend to an integrable function `f` in `L¹`, then their Fourier
integrals tend to `𝓕 f` uniformly, since `‖𝓕 gᵢ - 𝓕 f‖_∞ ≤ ‖gᵢ - f‖₁`. -/
theorem tendstoUniformly_fourier {ι : Type*} {l : Filter ι} {g : ι → V → E} (hf : Integrable f)
    (hg : ∀ i, Integrable (g i)) (h : Tendsto (fun i => eLpNorm (g i - f) 1 volume) l (𝓝 0)) :
    TendstoUniformly (fun i => 𝓕 (g i)) (𝓕 f) l := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h).eventually
    (gt_mem_nhds (by simpa using hε))] with i hi ξ
  rw [dist_eq_norm', ← Pi.sub_apply (𝓕 (g i)), ← (hg i).fourier_sub hf]
  refine (Real.norm_fourier_le_integral_norm _ _).trans_lt ?_
  rwa [integral_norm_eq_lintegral_eNorm ((hg i).1.sub hf.1),
    ← eLpNorm_one_eq_lintegral_eNorm ((hg i).1.sub hf.1)]

/-- If measurable sets `sᵢ` eventually contain almost every point, the Fourier integrals of the
cut-off functions `sᵢ.indicator f` of an integrable `f` tend to `𝓕 f` uniformly. -/
theorem tendstoUniformly_fourier_indicator {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {s : ι → Set V} (hf : Integrable f) (hs : ∀ i, MeasurableSet (s i))
    (h : ∀ᵐ x, ∀ᶠ i in l, x ∈ s i) :
    TendstoUniformly (fun i ↦ 𝓕 ((s i).indicator f)) (𝓕 f) l := by
  refine tendstoUniformly_fourier hf (fun i ↦ hf.indicator (hs i)) ?_
  -- By dominated convergence, `‖sᵢ.indicator f - f‖₁ → 0`.
  refine TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (C := 1) ENNReal.one_ne_top
    (.of_forall fun i ↦ hf.1.indicator (hs i)) (memLp_one_iff_integrable.2 hf)
    (.of_forall fun i ↦ ae_of_all _ fun x ↦ ?_)
    (h.mono fun x hx ↦ tendsto_const_nhds.congr' (hx.mono fun i hi ↦ by simp [hi]))
  by_cases hx : x ∈ s i <;> simp [hx]

section Duality

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G]
  [NormedSpace ℂ G] [CompleteSpace E] [CompleteSpace F] {g : V → F}

/-- **Self-duality of the Fourier transform** for integrable functions and a bounded bilinear
pairing: `∫ M (𝓕 f ξ) (g ξ) dξ = ∫ M (f x) (𝓕 g x) dx`. This is Mathlib's
`VectorFourier.integral_bilin_fourierIntegral_eq_flip` for the inner-product pairing. -/
theorem integral_bilin_fourier_eq (hf : Integrable f) (hg : Integrable g)
    (M : E →L[ℂ] F →L[ℂ] G) :
    ∫ ξ, M (𝓕 f ξ) (g ξ) = ∫ x, M (f x) (𝓕 g x) := by
  simpa using! VectorFourier.integral_bilin_fourierIntegral_eq_flip M (L := innerₗ V)
    Real.continuous_fourierChar continuous_inner hf hg

/-- **Self-duality of the inverse Fourier transform** for integrable functions and a bounded
bilinear pairing: `∫ M (𝓕⁻ f ξ) (g ξ) dξ = ∫ M (f x) (𝓕⁻ g x) dx`. -/
theorem integral_bilin_fourierInv_eq (hf : Integrable f) (hg : Integrable g)
    (M : E →L[ℂ] F →L[ℂ] G) :
    ∫ ξ, M (𝓕⁻ f ξ) (g ξ) = ∫ x, M (f x) (𝓕⁻ g x) := by
  rw [Real.fourierInv_eq_fourier_comp_neg, (hf.comp_neg).integral_bilin_fourier_eq hg M,
    ← integral_neg_eq_self]
  simp only [neg_neg, Real.fourierInv_eq_fourier_neg]

end Duality

end MeasureTheory.Integrable

namespace TauCeti

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The real part of the Fourier transform is bounded below by `-∫ ‖Φ‖` on any set. -/
theorem bddBelow_fourier_re_image (Φ : V → ℂ) (s : Set V) :
    BddBelow ((fun ξ ↦ (𝓕 Φ ξ).re) '' s) := by
  refine ⟨-∫ v, ‖Φ v‖, ?_⟩
  rintro _ ⟨ξ, -, rfl⟩
  exact neg_le_of_abs_le
    ((Complex.abs_re_le_norm _).trans (Real.norm_fourier_le_integral_norm _ ξ))

/-- Every value of the Fourier integral is bounded by the `L¹` norm: `‖𝓕 f w‖ₑ ≤ ‖f‖₁`. No
integrability is assumed; for a function outside `L¹` the Fourier integral vanishes. -/
theorem enorm_fourier_apply_le_eLpNorm_one (f : V → E) (w : V) :
    ‖𝓕 f w‖ₑ ≤ eLpNorm f 1 volume := by
  by_cases hf : Integrable f
  · rw [eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable, Real.fourier_eq]
    refine (eNorm_integral_le_lintegral_eNorm _).trans_eq ?_
    simp only [Circle.eNorm_smul]
  · simp [Real.fourier_eq_zero_of_not_integrable hf]

/-- The Fourier integral is bounded from `L¹` to `L^∞` with norm at most one:
`‖𝓕 f‖_∞ ≤ ‖f‖₁`. No integrability is assumed; for a function outside `L¹` the bound is trivial. -/
theorem eLpNorm_fourier_top_le (f : V → E) : eLpNorm (𝓕 f) ∞ volume ≤ eLpNorm f 1 volume := by
  by_cases hf : Integrable f
  · rw [eLpNorm_exponent_top hf.continuous_fourier.aestronglyMeasurable]
    exact eLpNormEssSup_le_of_ae_eNorm_bound (ae_of_all _ (enorm_fourier_apply_le_eLpNorm_one f))
  · have h : eLpNorm f 1 volume = ∞ := by
      by_contra h
      exact hf (memLp_one_iff_integrable.1
        ((memLp_iff_eLpNorm_of_ne_zero one_ne_zero).2 (lt_top_iff_ne_top.2 h)))
    rw [h]
    exact le_top

/-- The Fourier transform of an integrable function is in `L^∞`. -/
theorem _root_.MeasureTheory.Integrable.memLp_fourier_top {f : V → E} (hf : Integrable f) :
    MemLp (𝓕 f) ∞ volume :=
  (memLp_iff_eLpNorm_of_ne_zero ENNReal.top_ne_zero).2
    ((eLpNorm_fourier_top_le f).trans_lt (memLp_one_iff_integrable.2 hf).eLpNorm_lt_top)

/-- **The value at a point is controlled by the Fourier data.** If `u` is continuous at `x` and
almost everywhere the inverse Fourier transform of `v`, then for every `g`,
`‖u x - 𝓕⁻ g x‖ₑ ≤ ‖v - g‖₁`. -/
theorem _root_.ContinuousAt.enorm_sub_fourierInv_apply_le_eLpNorm_sub {u v : V → E} {x : V}
    (hu : ContinuousAt u x) (huv : u =ᵐ[volume] 𝓕⁻ v) (g : V → E) :
    ‖u x - 𝓕⁻ g x‖ₑ ≤ eLpNorm (v - g) 1 volume := by
  by_cases hvg : eLpNorm (v - g) 1 volume = ∞
  · simp [hvg]
  have hvg' : Integrable (v - g) :=
    memLp_one_iff_integrable.1
      ((memLp_iff_eLpNorm_of_ne_zero one_ne_zero).2 (lt_top_iff_ne_top.2 hvg))
  -- `𝓕⁻ v` is continuous, so it agrees with `u` at the continuity point `x`: otherwise they
  -- would differ on a neighbourhood of `x`, which has positive measure.
  have hcont : Continuous (𝓕⁻ v) := by
    by_cases hv : Integrable v
    · exact hv.continuous_fourierInv
    · simpa [Real.fourierInv_eq_zero_of_not_integrable hv] using continuous_zero
  have hux : u x = 𝓕⁻ v x := by
    by_contra hne
    refine (volume.measure_pos_of_mem_nhds ((hu.sub hcont.continuousAt).eventually_ne
      (sub_ne_zero.2 hne))).ne' (measure_eq_zero_iff_ae_notMem.2 ?_)
    filter_upwards [huv] with y hy using by simp [hy]
  rw [hux]
  by_cases hv : Integrable v
  · have hg : Integrable g := by simpa using hv.sub hvg'
    rw [Real.fourierInv_eq_fourier_neg, Real.fourierInv_eq_fourier_neg, ← Pi.sub_apply,
      ← hv.fourier_sub hg]
    exact enorm_fourier_apply_le_eLpNorm_one _ _
  · -- Otherwise `g` is not integrable either, and both inverse transforms vanish.
    have hg : ¬Integrable g := fun hg => hv (by simpa using hvg'.add hg)
    simp [Real.fourierInv_eq_zero_of_not_integrable hv,
      Real.fourierInv_eq_zero_of_not_integrable hg]

/-- **Vanishing at a point is preserved under convergence of the Fourier data.** Let `u i` be
functions continuous at `x` and vanishing there, each almost everywhere the inverse Fourier
transform of `v i`. If `v i → g` in `L¹`, then `𝓕⁻ g x = 0`. No convergence of `u i` is needed, so
for a nonzero complex Banach target this obstructs joint approximation in `Lᵖ ∩ 𝓕⁻¹(L¹)` for every
exponent `p`. At the origin the conclusion reads `∫ g = 0`. -/
theorem fourierInv_apply_eq_zero_of_tendsto_eLpNorm_sub {ι : Type*} {l : Filter ι} [l.NeBot]
    {u v : ι → V → E} {g : V → E} {x : V} (hu : ∀ i, ContinuousAt (u i) x)
    (hux : ∀ i, u i x = 0) (huv : ∀ i, u i =ᵐ[volume] 𝓕⁻ (v i))
    (h : Tendsto (fun i => eLpNorm (v i - g) 1 volume) l (𝓝 0)) : 𝓕⁻ g x = 0 := by
  have hle : ‖𝓕⁻ g x‖ₑ ≤ 0 := ge_of_tendsto' h fun i => by
    simpa [hux i] using (hu i).enorm_sub_fourierInv_apply_le_eLpNorm_sub (huv i) g
  simpa using hle

end TauCeti

namespace Real

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup E] [NormedSpace ℂ E]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The phase `ξ ↦ 𝐞 ⟪ξ, x⟫` of the inverse Fourier integral at `x` is continuous. -/
theorem continuous_fourierChar_inner_right (x : V) : Continuous fun ξ : V ↦ 𝐞 (inner ℝ ξ x) :=
  continuous_fourierChar.comp (continuous_id.inner continuous_const)

/-- **Differentiation under the inverse Fourier integral.** If `G s` is integrable at `s = t`,
a.e. strongly measurable for `s` near `t`, and differentiable in `s` with derivatives `G' s`
dominated near `t` by an integrable function, then `s ↦ 𝓕⁻ (G s) x` has derivative
`𝓕⁻ (G' t) x` at `t`. This is `hasDerivAt_integral_of_dominated_loc_of_deriv_le` for the
integrands `𝐞 ⟪ξ, x⟫ • G s ξ`, which have the same norms. -/
theorem hasDerivAt_fourierInv_of_dominated_loc_of_deriv_le {G G' : ℝ → V → E} {b : V → ℝ}
    {t : ℝ} {S : Set ℝ} (hS : S ∈ 𝓝 t) (hG : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (G s))
    (hGt : Integrable (G t)) (hG' : AEStronglyMeasurable (G' t))
    (hbd : ∀ᵐ ξ, ∀ s ∈ S, ‖G' s ξ‖ ≤ b ξ) (hb : Integrable b)
    (hd : ∀ᵐ ξ, ∀ s ∈ S, HasDerivAt (G · ξ) (G' s ξ) s) (x : V) :
    HasDerivAt (fun s ↦ 𝓕⁻ (G s) x) (𝓕⁻ (G' t) x) t := by
  have hc := continuous_fourierChar_inner_right x
  simp only [fourierInv_eq]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := fun s ξ ↦ 𝐞 (inner ℝ ξ x) • G' s ξ) hS
    (hG.mono fun s hs ↦ hc.aestronglyMeasurable.smul hs)
    (hGt.mono (hc.aestronglyMeasurable.smul hGt.1) (ae_of_all _ fun ξ ↦ by simp))
    (hc.aestronglyMeasurable.smul hG') ?_ hb
    (hd.mono fun ξ hξ s hs ↦ (hξ s hs).const_smul _)).2
  filter_upwards [hbd] with ξ hξ s hs
  rw [Circle.norm_smul]
  exact hξ s hs

/-- **Dominated convergence for the inverse Fourier integral.** If functions `f i`, uniformly
bounded and supported in a fixed closed ball, converge pointwise to `g`, then their inverse Fourier
integrals converge pointwise to that of `g`. -/
theorem tendsto_fourierInv_of_support_subset_closedBall {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {f : ι → V → E} {g : V → E} {r A : ℝ}
    (hf : ∀ i, AEStronglyMeasurable (f i))
    (hr : ∀ i, Function.support (f i) ⊆ Metric.closedBall 0 r)
    (hA : ∀ i ξ, ‖f i ξ‖ ≤ A) (hfg : ∀ ξ, Tendsto (fun i ↦ f i ξ) l (𝓝 (g ξ))) (x : V) :
    Tendsto (fun i ↦ 𝓕⁻ (f i) x) l (𝓝 (𝓕⁻ g x)) := by
  simp only [fourierInv_eq]
  refine tendsto_integral_filter_of_dominated_convergence
    ((Metric.closedBall 0 r).indicator fun _ ↦ A)
    (.of_forall fun i ↦ (continuous_fourierChar_inner_right x).aestronglyMeasurable.smul (hf i))
    (.of_forall fun i ↦ .of_forall fun ξ ↦ ?_)
    ((integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator
      measurableSet_closedBall) (.of_forall fun ξ ↦ (hfg ξ).const_smul _)
  rw [Circle.norm_smul]
  by_cases hξ : ξ ∈ Metric.closedBall (0 : V) r
  · rw [Set.indicator_of_mem hξ]
    exact hA i ξ
  · rw [Set.indicator_of_notMem hξ, Function.notMem_support.1 fun h ↦ hξ (hr i h), norm_zero]

end Real
