/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.LpSpace
public import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
public import TauCeti.Analysis.Fourier.Continuous
public import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# The Fourier integral on `L¹ ∩ L²`

On a finite-dimensional real inner product space `E`, Mathlib has two Fourier transforms: the
Fourier integral `𝓕 f ξ = ∫ 𝐞(-⟪x, ξ⟫) • f x` of a function, and the Fourier transform on
`L²(E, F)` (`MeasureTheory.Lp.fourierTransformₗᵢ`), obtained by extending the Fourier transform of
Schwartz functions by continuity. This file proves **Plancherel's theorem on `L¹ ∩ L²`**: if `f`
is integrable and square integrable, then `𝓕 f` is square integrable with `‖𝓕 f‖₂ = ‖f‖₂`, and
the Fourier integral preserves the `L²` inner product of two such functions (Parseval's identity).

It rests on the fact that the two transforms agree on `L¹ ∩ L²`: the `L²` Fourier
transform of the class of such an `f` is almost everywhere the Fourier integral of `f`. Both are
the Fourier transform of `f` as a tempered distribution
(`MeasureTheory.Lp.fourier_toTemperedDistribution_eq`,
`MeasureTheory.Lp.fourier_toTemperedDistribution_apply`), and an `L²` function is determined
almost everywhere by its pairings with Schwartz functions.

Together with the `L¹ → L^∞` bound `‖𝓕 f‖_∞ ≤ ‖f‖₁` (`TauCeti.eLpNorm_fourier_top_le`), these are
the two endpoint estimates which the Riesz–Thorin theorem interpolates to the Hausdorff–Young
inequality, in `TauCeti.Analysis.Fourier.HausdorffYoung`.

The file also records the Fourier transform of an `L²` derivative: if the tempered distribution
`f` has a Fourier transform `v ∈ L^q`, `1 ≤ q`, and the derivative `∂_m f` is an `L²` function
`d`, then `𝓕 d(ξ) = 2πi⟪ξ, m⟫ v(ξ)` almost everywhere; the reflection formula
`𝓕⁻ f(ξ) = 𝓕 f(-ξ)` for `f ∈ L²`, with its consequence `𝓕 (𝓕 f)(ξ) = f(-ξ)`; and the Fourier
transform of an `L²` dilation: the `L²` Fourier transform turns the normalized dilation `D_r` into
`D_{r⁻¹}`.

## Main declarations

* `MeasureTheory.Integrable.coeFn_fourier_toLp`: on `L¹ ∩ L²` the `L²` Fourier transform is the
  Fourier integral.
* `MeasureTheory.Integrable.coeFn_fourier_compLp`: the same for `L ∘ w`, with `L` continuous
  linear and `w ∈ L¹ ∩ L²`.
* `MeasureTheory.Integrable.eLpNorm_fourier_two_eq`: Plancherel's theorem on `L¹ ∩ L²`.
* `MeasureTheory.Integrable.memLp_fourier_two`: the Fourier integral of a function in `L¹ ∩ L²`
  lies in `L²`.
* `MeasureTheory.Integrable.memLp_fourier_two_iff`: for `g ∈ L¹`, `𝓕 g ∈ L²` exactly when
  `g ∈ L²`.
* `MeasureTheory.Integrable.integral_inner_fourier_fourier`: Parseval's identity on `L¹ ∩ L²`.
* `MeasureTheory.Lp.fourier_ae_eq_of_lineDerivOp_eq`: the Fourier transform of an `L²` derivative
  `∂_m f` is `2πi⟪ξ, m⟫ 𝓕f`.
* `MeasureTheory.Lp.fourierTransformₗᵢ_apply`: the linear isometry `Lp.fourierTransformₗᵢ` is the
  Fourier transform `𝓕` on `L²`.
* `MeasureTheory.Lp.ext_fourier`: two `L²` functions with almost everywhere equal Fourier
  transforms are equal, and `MeasureTheory.Lp.eq_zero_iff_fourier_ae_eq_zero`, its form for `0`.
* `MeasureTheory.Lp.coeFn_fourierInv`: `𝓕⁻ f ξ = 𝓕 f (-ξ)` almost everywhere, for `f ∈ L²`.
* `MeasureTheory.Lp.coeFn_fourier_fourier`: `𝓕 (𝓕 f) ξ = f (-ξ)` almost everywhere, for `f ∈ L²`.
* `MeasureTheory.Lp.eLpNorm_fourier_eq`: Plancherel, `‖𝓕 f‖_{L²} = ‖f‖_{L²}` for the
  representative of `𝓕 f`.
* `MeasureTheory.Integrable.eLpNorm_fourier_sub_fourier_toLp`: `‖𝓕 g − 𝓕 f‖₂ = ‖g − f‖₂` for
  `g ∈ L¹` and `f ∈ L²`.
* `MeasureTheory.Lp.fourier_dilateLp`: the `L²` Fourier transform turns the normalized dilation
  `D_r` of `L²` into `D_{r⁻¹}`.
* `MeasureTheory.Lp.memLp_top_of_integrable_fourier`: an `L²` function with integrable Fourier
  transform is essentially bounded.
* `MeasureTheory.Lp.integrable_of_ae_bandlimited`: an `L²` function that vanishes outside a ball is
  integrable.
* `MeasureTheory.MemLp.memLp_top_of_fourier_support`: an `L²` function whose Fourier transform
  vanishes outside a ball is essentially bounded.

## References

* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Section 2.2.4.
* E. M. Stein, G. Weiss, *Introduction to Fourier Analysis on Euclidean Spaces*, Chapter I,
  Theorem 2.1.
-/

public section

open MeasureTheory
open scoped ENNReal FourierTransform

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

namespace MeasureTheory.Integrable

variable [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] {f : E → F}

/-- On `L¹ ∩ L²` the Fourier transform on `L²` is the Fourier integral: for `f` integrable and
square integrable, the `L²` Fourier transform of the class of `f` is almost everywhere `𝓕 f`. -/
theorem coeFn_fourier_toLp (hf : Integrable f) (hf₂ : MemLp f 2) :
    ⇑(𝓕 (hf₂.toLp f) : Lp F 2 (volume : Measure E)) =ᵐ[volume] 𝓕 f := by
  refine Lp.ae_eq_of_toTemperedDistribution_apply_eq _ hf.continuous_fourier.locallyIntegrable
    fun φ => ?_
  rw [← Lp.fourier_toTemperedDistribution_eq]
  exact Lp.fourier_toTemperedDistribution_apply _ hf hf₂.coeFn_toLp φ

/-- For a continuous linear map `L` and an integrable `w ∈ L²`, the `L²` Fourier transform of
`L ∘ w` is almost everywhere the Fourier integral of `x ↦ L (w x)`. -/
theorem coeFn_fourier_compLp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {w : Lp G 2 (volume : Measure E)} (hw : Integrable w) (L : G →L[ℝ] F) :
    ⇑(𝓕 (L.compLp w) : Lp F 2 (volume : Measure E)) =ᵐ[volume] 𝓕 fun x ↦ L (w x) := by
  have hf₂ : MemLp (fun x ↦ L (w x)) 2 := L.comp_memLp' (Lp.memLp w)
  have hL : L.compLp w = hf₂.toLp _ := by
    refine Lp.ext ?_
    filter_upwards [L.coeFn_compLp w, hf₂.coeFn_toLp] with x h₁ h₂
    rw [h₁, h₂]
  rw [hL]
  exact (L.integrable_comp hw).coeFn_fourier_toLp hf₂

/-- On `L¹ ∩ L²`, the inverse Fourier transform on `L²` agrees almost everywhere with the
inverse Fourier integral. -/
theorem coeFn_fourierInv_toLp (hf : Integrable f) (hf₂ : MemLp f 2) :
    ⇑(𝓕⁻ (hf₂.toLp f) : Lp F 2 (volume : Measure E)) =ᵐ[volume] 𝓕⁻ f := by
  have hc : Continuous (𝓕⁻ f) := by
    rw [Real.fourierInv_eq_fourier_comp_neg]
    have hn := (Measure.measurePreserving_neg (volume : Measure E)).integrable_comp_of_integrable hf
    exact hn.continuous_fourier
  refine Lp.ae_eq_of_toTemperedDistribution_apply_eq _ hc.locallyIntegrable fun φ ↦ ?_
  rw [← Lp.fourierInv_toTemperedDistribution_eq]
  exact Lp.fourierInv_toTemperedDistribution_apply _ hf hf₂.coeFn_toLp φ

/-- **Plancherel's theorem on `L¹ ∩ L²`.** The Fourier integral of an integrable, square
integrable function has the same `L²` norm as the function. -/
theorem eLpNorm_fourier_two_eq (hf : Integrable f) (hf₂ : MemLp f 2) :
    eLpNorm (𝓕 f) 2 volume = eLpNorm f 2 volume := by
  rw [← eLpNorm_congr_ae (hf.coeFn_fourier_toLp hf₂), ← eLpNorm_congr_ae hf₂.coeFn_toLp,
    ← ENNReal.toReal_eq_toReal_iff' (Lp.eLpNorm_ne_top _) (Lp.eLpNorm_ne_top _), ← Lp.norm_def,
    ← Lp.norm_def, Lp.norm_fourier_eq]

/-- Plancherel in integral form. The Fourier integral preserves the integral of the
squared norm on `L¹ ∩ L²`. -/
theorem integral_norm_fourier_sq_eq (hf : Integrable f) (hf₂ : MemLp f 2) :
    ∫ ξ, ‖𝓕 f ξ‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  rw [integral_norm_sq_eq_toReal_eLpNorm_sq hf.continuous_fourier.aestronglyMeasurable,
    hf.eLpNorm_fourier_two_eq hf₂, integral_norm_sq_eq_toReal_eLpNorm_sq hf.aestronglyMeasurable]

/-- The Fourier integral of an integrable, square integrable function is square integrable. -/
theorem memLp_fourier_two (hf : Integrable f) (hf₂ : MemLp f 2) : MemLp (𝓕 f) 2 :=
  (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2
    ((hf.eLpNorm_fourier_two_eq hf₂).trans_lt hf₂.eLpNorm_lt_top)

open scoped SchwartzMap in
/-- The Fourier integral of an integrable function is square integrable exactly when the function
is. -/
@[simp]
theorem memLp_fourier_two_iff {g : E → F} (hg : Integrable g) :
    MemLp (𝓕 g) 2 ↔ MemLp g 2 := by
  refine ⟨fun h ↦ ?_, hg.memLp_fourier_two⟩
  -- As tempered distributions, `g` is the inverse Fourier transform of `𝓕 g ∈ L²`.
  set u : Lp F 1 (volume : Measure E) := (memLp_one_iff_integrable.mpr hg).toLp g
  have hu : u =ᵐ[volume] g := MemLp.coeFn_toLp _
  have hd : 𝓕 (u : 𝓢'(E, F)) = (h.toLp (𝓕 g) : Lp F 2 (volume : Measure E)) := by
    ext φ
    rw [Lp.fourier_toTemperedDistribution_apply u hg hu, h.toTemperedDistribution_toLp_apply]
  have hu' : (u : 𝓢'(E, F)) = (𝓕⁻ (h.toLp (𝓕 g)) : Lp F 2 (volume : Measure E)) := by
    rw [← Lp.fourierInv_toTemperedDistribution_eq, ← hd, FourierTransform.fourierInv_fourier_eq]
  have hae := Lp.toTemperedDistribution_eq_toTemperedDistribution_iff.mp hu'
  exact (Lp.memLp _).ae_eq (hae.symm.trans hu)

open scoped ComplexInnerProductSpace in
/-- **Parseval's identity on `L¹ ∩ L²`.** The Fourier integrals of two integrable, square
integrable functions have the same `L²` inner product as the functions. -/
theorem integral_inner_fourier_fourier (hf : Integrable f) (hf₂ : MemLp f 2) {g : E → F}
    (hg : Integrable g) (hg₂ : MemLp g 2) :
    ∫ ξ, ⟪𝓕 f ξ, 𝓕 g ξ⟫ = ∫ x, ⟪f x, g x⟫ := by
  have h := Lp.inner_fourier_eq (hf₂.toLp f) (hg₂.toLp g)
  rw [L2.inner_def, L2.inner_def] at h
  calc ∫ ξ, ⟪𝓕 f ξ, 𝓕 g ξ⟫
      = ∫ ξ, ⟪(𝓕 (hf₂.toLp f) : Lp F 2 (volume : Measure E)) ξ,
          (𝓕 (hg₂.toLp g) : Lp F 2 (volume : Measure E)) ξ⟫ := by
        refine integral_congr_ae ?_
        filter_upwards [hf.coeFn_fourier_toLp hf₂, hg.coeFn_fourier_toLp hg₂] with ξ h₁ h₂
        rw [h₁, h₂]
    _ = ∫ x, ⟪f x, g x⟫ := by
        rw [h]
        refine integral_congr_ae ?_
        filter_upwards [hf₂.coeFn_toLp, hg₂.coeFn_toLp] with x h₁ h₂
        rw [h₁, h₂]

end MeasureTheory.Integrable

namespace MeasureTheory.Lp

open TemperedDistribution
open scoped LineDeriv SchwartzMap Real

variable [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The linear isometry `Lp.fourierTransformₗᵢ` is the Fourier transform `𝓕` on `L²`. -/
@[simp]
theorem fourierTransformₗᵢ_apply (f : Lp F 2 (volume : Measure E)) :
    fourierTransformₗᵢ E F f = 𝓕 f :=
  rfl

/-- The inverse of the linear isometry `Lp.fourierTransformₗᵢ` is the inverse Fourier transform
`𝓕⁻` on `L²`. -/
@[simp]
theorem fourierTransformₗᵢ_symm_apply (f : Lp F 2 (volume : Measure E)) :
    (fourierTransformₗᵢ E F).symm f = 𝓕⁻ f :=
  rfl

/-- **Fourier uniqueness on `L²`.** Two `L²` functions whose Fourier transforms agree almost
everywhere are equal. -/
theorem ext_fourier {f g : Lp F 2 (volume : Measure E)}
    (h : (𝓕 f : Lp F 2 (volume : Measure E)) =ᵐ[volume] (𝓕 g : Lp F 2 (volume : Measure E))) :
    f = g :=
  (fourierTransformₗᵢ E F).injective (Lp.ext h)

/-- An `L²` function vanishes exactly when its Fourier transform vanishes almost everywhere. -/
theorem eq_zero_iff_fourier_ae_eq_zero {f : Lp F 2 (volume : Measure E)} :
    f = 0 ↔ (𝓕 f : Lp F 2 (volume : Measure E)) =ᵐ[volume] 0 := by
  rw [← (fourierTransformₗᵢ E F).map_eq_zero_iff, fourierTransformₗᵢ_apply,
    Lp.eq_zero_iff_ae_eq_zero]

/-- **The Fourier transform of a derivative.** If a tempered distribution `f` has the `L^q`
Fourier transform `v` and its derivative in the direction `m` is an `L²` function `d`, then
`𝓕 d(ξ) = 2πi⟪ξ, m⟫ v(ξ)` almost everywhere. -/
theorem fourier_ae_eq_of_lineDerivOp_eq {f : 𝓢'(E, F)} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {v : Lp F q (volume : Measure E)} {d : Lp F 2 (volume : Measure E)} (hv : 𝓕 f = v) {m : E}
    (hd : ∂_{m} f = d) :
    𝓕 d =ᵐ[volume] fun ξ ↦ (2 * π * Complex.I * inner ℝ ξ m) • v ξ := by
  rw [← toTemperedDistribution_eq_smulLeftCLM_iff (by fun_prop),
    ← fourier_toTemperedDistribution_eq, ← hd, fourier_lineDerivOp_eq, hv]
  exact (DFunLike.congr_fun (smulLeftCLM_smul (F := F) (g := fun ξ : E ↦ (inner ℝ ξ m : ℂ))
    (by fun_prop) (2 * π * Complex.I)) _).symm

/-- The inverse Fourier transform on `L²` is the reflection of the Fourier transform:
`𝓕⁻ f ξ = 𝓕 f (-ξ)` for almost every `ξ`. -/
theorem coeFn_fourierInv (f : Lp F 2 (volume : Measure E)) :
    (𝓕⁻ f : Lp F 2 (volume : Measure E)) =ᵐ[volume] fun ξ ↦ 𝓕 f (-ξ) := by
  have hneg := (Lp.memLp (𝓕 f)).comp_measurePreserving (Measure.measurePreserving_neg volume)
  refine ae_eq_of_toTemperedDistribution_apply_eq _ (hneg.locallyIntegrable (by norm_num))
    fun φ ↦ ?_
  -- Reflecting the test function turns its inverse Fourier transform into its Fourier transform.
  set ψ : 𝓢(E, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (LinearIsometryEquiv.neg ℝ (E := E)).toContinuousLinearEquiv φ
  have hψ : 𝓕 ψ = 𝓕⁻ φ := by
    ext ξ
    simp [ψ, SchwartzMap.fourierInv_apply_eq_fourier_neg]
  calc ((𝓕⁻ f : Lp F 2 (volume : Measure E)) : 𝓢'(E, F)) φ
      = ((𝓕 f : Lp F 2 (volume : Measure E)) : 𝓢'(E, F)) ψ := by
        rw [← fourierInv_toTemperedDistribution_eq, TemperedDistribution.fourierInv_apply, ← hψ,
          ← TemperedDistribution.fourier_apply, fourier_toTemperedDistribution_eq]
    _ = ∫ ξ, φ ξ • 𝓕 f (-ξ) := by
        rw [toTemperedDistribution_apply, ← integral_neg_eq_self]
        simp [ψ, SchwartzMap.compCLMOfContinuousLinearEquiv_apply]

/-- Applying the Fourier transform on `L²` twice reflects the variable:
`𝓕 (𝓕 f) ξ = f (-ξ)` for almost every `ξ`, for `f ∈ L²`. -/
theorem coeFn_fourier_fourier (f : Lp F 2 (volume : Measure E)) :
    (𝓕 (𝓕 f : Lp F 2 (volume : Measure E)) : Lp F 2 (volume : Measure E)) =ᵐ[volume]
      fun ξ ↦ f (-ξ) := by
  have hneg := (Measure.measurePreserving_neg (volume : Measure E)).quasiMeasurePreserving
  filter_upwards [hneg.ae (coeFn_fourierInv (𝓕 f : Lp F 2 (volume : Measure E)))] with ξ hξ
  rw [neg_neg, FourierTransform.fourierInv_fourier_eq] at hξ
  exact hξ.symm

/-- **Plancherel's theorem** for the `L²` seminorm of the representative of `𝓕 f`:
`‖𝓕 f‖_{L²} = ‖f‖_{L²}`. -/
@[simp]
theorem eLpNorm_fourier_eq (f : Lp F 2 (volume : Measure E)) :
    eLpNorm (𝓕 f : Lp F 2 (volume : Measure E)) 2 volume = ‖f‖ₑ := by
  rw [← Lp.eNorm_def, ← ofReal_norm, Lp.norm_fourier_eq, ofReal_norm]

/-- An `L²` function with an integrable Fourier transform is essentially bounded. -/
theorem memLp_top_of_integrable_fourier (f : Lp F 2 (volume : Measure E))
    (hf : Integrable (𝓕 f : Lp F 2 (volume : Measure E)) volume) : MemLp f ∞ volume := by
  have h := hf.coeFn_fourierInv_toLp (Lp.memLp (𝓕 f))
  rw [Lp.toLp_coeFn, FourierTransform.fourierInv_fourier_eq] at h
  refine memLp_top_of_bound (Lp.aestronglyMeasurable f) (∫ ξ, ‖𝓕 f ξ‖) ?_
  filter_upwards [h] with x hx
  rw [hx, Real.fourierInv_eq_fourier_neg]
  exact Real.norm_fourier_le_integral_norm _ _

/-! ### Dilations -/

section Dilation

open Measure Module

/-- `MeasureTheory.Lp.fourier_dilateLp` for the class of a Schwartz function. -/
private theorem fourier_dilateLp_toLp {r : ℝ} (hr : 0 < r) (φ : 𝓢(E, F)) :
    𝓕 (dilateLp volume ℝ 2 r hr (φ.toLp 2)) =
      dilateLp volume ℝ 2 r⁻¹ (inv_pos.2 hr) (𝓕 (φ.toLp 2)) := by
  set g : E → F := fun x ↦ r ^ (-((finrank ℝ E : ℝ) / 2)) • φ (r⁻¹ • x)
  -- The dilated class is represented by the dilated Schwartz function `g`.
  have hg : ⇑(dilateLp volume ℝ 2 r hr (φ.toLp 2)) =ᵐ[volume] g := by
    simpa only [ENNReal.toReal_ofNat] using
      coeFn_dilateLp_of_ae_eq (𝕜 := ℝ) hr (φ.coeFn_toLp two_ne_zero)
  have hg₂ : MemLp g 2 volume := (Lp.memLp _).ae_eq hg
  have hg₁ : Integrable g volume := (φ.integrable.comp_smul (inv_ne_zero hr.ne')).smul _
  have hD : dilateLp volume ℝ 2 r hr (φ.toLp 2) = hg₂.toLp g :=
    Lp.ext (hg.trans hg₂.coeFn_toLp.symm)
  rw [hD]
  refine Lp.ext ?_
  rw [SchwartzMap.toLp_fourier_eq]
  filter_upwards [hg₁.coeFn_fourier_toLp hg₂,
    coeFn_dilateLp_of_ae_eq (𝕜 := ℝ) (inv_pos.2 hr) ((𝓕 φ).coeFn_toLp two_ne_zero)] with ξ h₁ h₂
  rw [h₁, h₂, ENNReal.toReal_ofNat]
  have hc : 𝓕 g ξ = r ^ (-((finrank ℝ E : ℝ) / 2)) • 𝓕 (fun x ↦ φ (r⁻¹ • x)) ξ := by
    simp only [g, Real.fourier_eq, smul_comm _ (r ^ (-((finrank ℝ E : ℝ) / 2))), integral_smul]
  rw [hc, TauCeti.fourier_comp_smul, inv_inv, smul_smul]
  congr 1
  rw [abs_of_pos (by positivity), inv_pow, inv_inv, Real.inv_rpow hr.le, ← Real.rpow_neg hr.le,
    ← Real.rpow_add_natCast hr.ne']
  ring_nf

/-- **The `L²` Fourier transform of a dilation.** The Fourier transform on `L²` turns the normalized
dilation by `r > 0` into the normalized dilation by `r⁻¹`: replacing `f` by
`r ^ (-n/2) • f (r⁻¹ • ·)` replaces `𝓕 f` by `r ^ (n/2) • 𝓕 f (r • ·)`. -/
theorem fourier_dilateLp {r : ℝ} (hr : 0 < r) (f : Lp F 2 (volume : Measure E)) :
    𝓕 (dilateLp volume ℝ 2 r hr f) = dilateLp volume ℝ 2 r⁻¹ (inv_pos.2 hr) (𝓕 f) := by
  have hc₁ : Continuous fun f : Lp F 2 (volume : Measure E) ↦ 𝓕 (dilateLp volume ℝ 2 r hr f) :=
    FourierTransform.continuous_fourier.comp (dilateLp volume ℝ 2 r hr).continuous
  have hc₂ : Continuous fun f : Lp F 2 (volume : Measure E) ↦
      dilateLp volume ℝ 2 r⁻¹ (inv_pos.2 hr) (𝓕 f) :=
    (dilateLp volume ℝ 2 r⁻¹ (inv_pos.2 hr)).continuous.comp FourierTransform.continuous_fourier
  exact congrFun ((SchwartzMap.denseRange_toLpCLM (F := F) (E := E) (p := 2) (μ := volume)
    ENNReal.ofNat_ne_top).equalizer hc₁ hc₂ (funext fun φ ↦ fourier_dilateLp_toLp hr φ)) f

end Dilation

end MeasureTheory.Lp

namespace MeasureTheory.Integrable

variable [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] {f : E → F}

/-- **Plancherel's theorem for approximations.** For an integrable function `g` and `f ∈ L²`, the
distance in `L²` from the Fourier integral of `g` to the `L²` Fourier transform of `f` is the
distance from `g` to `f`. If `g ∉ L²`, both are infinite. -/
theorem eLpNorm_fourier_sub_fourier_toLp {g : E → F} (hg : Integrable g)
    (hf : MemLp f 2) :
    eLpNorm (𝓕 g - ⇑(𝓕 (hf.toLp f) : Lp F 2 (volume : Measure E))) 2 volume =
      eLpNorm (g - f) 2 volume := by
  by_cases hg₂ : MemLp g 2
  · calc eLpNorm (𝓕 g - ⇑(𝓕 (hf.toLp f) : Lp F 2 (volume : Measure E))) 2 volume
        = eLpNorm (𝓕 ((hg₂.sub hf).toLp (g - f)) : Lp F 2 (volume : Measure E)) 2 volume := by
          rw [MemLp.toLp_sub hg₂ hf, FourierTransform.fourier_sub]
          exact eLpNorm_congr_ae (((hg.coeFn_fourier_toLp hg₂).symm.sub .rfl).trans
            (Lp.coeFn_sub _ _).symm)
      _ = eLpNorm (g - f) 2 volume := by
          rw [Lp.eLpNorm_fourier_eq, Lp.eNorm_toLp]
  · have htop {h k : E → F} (hh : ¬MemLp h 2) (hk : MemLp k 2) :
        eLpNorm (h - k) 2 volume = ∞ := by
      by_contra hne
      exact hh ((memLp_sub_iff_memLp_left hk).1
        ((memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (lt_top_iff_ne_top.2 hne)))
    rw [htop hg₂ hf, htop (hg.memLp_fourier_two_iff.not.mpr hg₂) (Lp.memLp _)]

end MeasureTheory.Integrable

namespace MeasureTheory.Lp

open Metric
open scoped Real

/-- A square-integrable function on a finite-dimensional real inner product space that vanishes
almost everywhere outside a ball centred at zero is integrable. The radius `t / (2 * π)` is that of
the frequencies `ξ` with `2 * π * ‖ξ‖ ≤ t`. -/
theorem integrable_of_ae_bandlimited [NormedAddCommGroup F] {t : ℝ}
    (g : Lp F 2 (volume : Measure E)) (h : ∀ᵐ ξ ∂volume, t < 2 * π * ‖ξ‖ → g ξ = 0) :
    Integrable (fun ξ ↦ g ξ) := by
  refine (Lp.memLp g).integrable_of_ae_notMem_eq_zero one_le_two
    (s := closedBall 0 (t / (2 * π))) measure_closedBall_lt_top.ne ?_
  filter_upwards [h] with ξ hξ hK
  apply hξ
  rwa [mem_closedBall_zero_iff, not_le, div_lt_iff₀' Real.two_pi_pos] at hK

end MeasureTheory.Lp

namespace MeasureTheory.MemLp

/-- A band-limited `L²` function on a finite-dimensional real inner product space is essentially
bounded: if `f ∈ L²` and `𝓕 f` vanishes almost everywhere on `‖ξ‖ > a`, then `f ∈ L^∞`. -/
theorem memLp_top_of_fourier_support [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] {f : E → F} {a : ℝ} (hf : MemLp f 2)
    (hfs : ∀ᵐ ξ, a < ‖ξ‖ → (𝓕 (hf.toLp f) : Lp F 2 (volume : Measure E)) ξ = 0) :
    MemLp f ∞ := by
  refine (memLp_congr_ae hf.coeFn_toLp).1 (Lp.memLp_top_of_integrable_fourier (hf.toLp f)
    (Lp.integrable_of_ae_bandlimited (t := 2 * Real.pi * a) _ ?_))
  filter_upwards [hfs] with ξ hξ h
  exact hξ (lt_of_mul_lt_mul_left h Real.two_pi_pos.le)

end MeasureTheory.MemLp
