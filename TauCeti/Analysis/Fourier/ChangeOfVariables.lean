/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.Module
import TauCeti.Analysis.Fourier.CharacterAnnihilator
import TauCeti.Analysis.Fourier.Continuous
public import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.MeasureTheory.Integral.Bochner.Affine
import TauCeti.MeasureTheory.Integral.Bochner.Star

/-!
# Linear change of variables for the Fourier transform

Precomposing a function by a continuous real linear automorphism rescales its Fourier transform
by the inverse absolute determinant and precomposes it by the adjoint of the inverse. This is the
change of coordinates needed to transport Fourier identities from the standard integer lattice
to an arbitrary full lattice. For a dilation `x ↦ c • x` it reads
`𝓕 (f (c • ·)) y = |c ^ n|⁻¹ • 𝓕 f (c⁻¹ • y)` in dimension `n`, for every real `c`. Hence, for
`c ≠ 0`, dilating a function by `c` does not change the `L¹` norm of its inverse Fourier transform
and multiplies the moment `∫ ‖y‖ ^ s ‖𝓕⁻ f y‖` of order `s` of that inverse Fourier transform by
`|c| ^ s`, while for `R > 0` replacing `g` by `g (R⁻¹ • ·)` multiplies the `Lʳ` norms of its
Fourier transform and of its inverse Fourier transform by `R ^ (n - n / r)`.

The Jacobian factor comes from the linear change of variables
`MeasureTheory.Measure.integral_comp_linearMap`. The formulas use the total Bochner
integral, so no integrability hypothesis is necessary. They apply to functions with values in any
complex normed space, including Schwartz functions by coercion.

For Mathlib's transform `VectorFourier.fourierIntegral e μ L` with an arbitrary character `e` and
pairing `L`, rescaling the measure by `c` rescales the transform by `c`, and so the double
transform by `c ^ 2`. Over `ℝ`, replacing the pairing by `(x, y) ↦ L (A x) y` for a linear
automorphism `A` multiplies the transform by `|det A|⁻¹`.

## Main results

* `ContinuousLinearEquiv.fourier_comp`: change of variables for the Fourier transform.
* `ContinuousLinearEquiv.fourierInv_comp`: the corresponding inverse-transform formula.
* `Function.IsRadial.fourier`, `Function.IsRadial.fourierInv`: the Fourier and inverse Fourier
  transforms preserve radiality.
* `ContinuousLinearEquiv.eLpNorm_fourierInv_comp`: composing frequency data with `A`
  multiplies the inverse Fourier `Lᵖ` seminorm by `|det A| ^ (1 / p - 1)`.
* `TauCeti.fourier_comp_smul`, `TauCeti.fourierInv_comp_smul`: the dilation formulas.
* `TauCeti.fourier_const`, `TauCeti.fourierInv_const`: on a nonzero space the (inverse) Fourier
  transform of a constant vanishes.
* `TauCeti.fourier_inv_pow_finrank_smul_comp_inv_smul`,
  `TauCeti.fourierInv_inv_pow_finrank_smul_comp_inv_smul`: for `c > 0`, the `L¹`-normalized
  dilation `c⁻ⁿ f (c⁻¹ • ·)` has (inverse) Fourier transform `𝓕 f (c • ·)` (`𝓕⁻ f (c • ·)`).
* `TauCeti.support_fourier_comp_smul`: for `c ≠ 0`, dilating a function by `c` dilates the
  support of its Fourier transform by `c`.
* `TauCeti.integral_norm_rpow_mul_norm_fourierInv_comp_smul`,
  `TauCeti.integral_norm_pow_mul_norm_fourierInv_comp_smul`: for `c ≠ 0`, dilation by `c`
  multiplies the moment of order `s` of the inverse Fourier transform by `|c| ^ s`, for real `s`
  and for natural `s = k`.
* `TauCeti.integral_norm_fourierInv_comp_smul`: dilation by `c ≠ 0` preserves the `L¹` norm of the
  inverse Fourier transform.
* `TauCeti.eLpNorm_fourier_comp_inv_smul`, `TauCeti.eLpNorm_fourierInv_comp_inv_smul`: for
  `R > 0`, replacing `g` by `g (R⁻¹ • ·)` multiplies the `Lʳ` norms of the Fourier transform and
  of the inverse Fourier transform by `R ^ (n - n / r)`.
* `TauCeti.fourier_comp_sub_const`, `TauCeti.fourierInv_comp_sub_const`,
  `TauCeti.support_fourier_comp_sub_const`: translating a function by `a` multiplies its Fourier
  transform by the character `𝐞 (-⟪a, ·⟫)`, and its inverse Fourier transform by `𝐞 ⟪a, ·⟫`, so
  the support of the Fourier transform does not change.
* `MeasureTheory.Integrable.fourier_comp_add_right_sub`: the increment `x ↦ f (x + h) - f x` of an
  integrable function has Fourier transform `(𝐞 ⟪h, ·⟫ - 1) • 𝓕 f`.
* `TauCeti.integral_norm_fourierInv_comp_sub_const`: translation preserves the `L¹` norm of the
  inverse Fourier transform.
* `TauCeti.fourier_comp_inv_smul_sub`,
  `TauCeti.integral_norm_rpow_mul_norm_fourier_comp_inv_smul_sub`: the translated dilation
  `f (R⁻¹ • (· - a))` has Fourier transform `𝐞 (-⟪a, ·⟫) • |R| ^ n • 𝓕 f (R • ·)`, whose moment of
  order `s` is, for `R ≠ 0`, `|R| ^ (-s)` times that of `𝓕 f`.
* `TauCeti.fourier_fourierChar_smul_comp_const_sub_smul`: modulation of a reflected,
  translated and dilated kernel.
* `TauCeti.fourier_fourierChar_smul`: modulation by the character `𝐞 ⟪·, c⟫` translates the
  Fourier transform by `c`.
* `TauCeti.fourierInv_fourierChar_smul`: modulation by `𝐞 ⟪·, c⟫` translates the inverse
  Fourier transform by `-c`.
* `TauCeti.fourier_smul_const`: the Fourier transform of `f · • v` is `𝓕 f · • v`, and
  `TauCeti.fourier_sum_smul_const` its form for finite sums of integrable functions.
  `TauCeti.fourierInv_smul_const` is the inverse-transform identity.
* `Real.conj_fourier_apply`: conjugating the Fourier transform of a scalar function reflects
  and conjugates its input. `Real.star_fourierInv_apply` gives the inverse-transform identity
  for values in any complex normed space with a continuous conjugate-linear involution.
* `Real.fourier_star_apply`: the Fourier transform of `star v` at `x` is the conjugate of that of
  `v` at `-x`.
* `TauCeti.exp_inner_mul_I_eq_fourierChar`: the exponential `exp(i ⟪y, ξ⟫)` is the Fourier
  character at the frequency `ξ / 2π`.
* `VectorFourier.fourierIntegral_smul_measure`,
  `VectorFourier.fourierIntegral_fourierIntegral_smul_measure`: rescaling the measures by `c`
  multiplies the transform by `c` and the double transform by `c ^ 2`.
* `VectorFourier.fourierIntegral_comp_of_map_eq_smul`: change of variables under a measurable
  embedding that scales the measure, at frequencies related by the pairing.
* `VectorFourier.fourierIntegral_comp_linearEquiv`: the transform for the pairing
  `(x, y) ↦ L (A x) y` is `|det A|⁻¹` times the transform of `f ∘ A⁻¹` for `L`.
* `VectorFourier.fourierIntegral_eq_fourierIntegral_flip`: if `L (τ x) y = L y x`, the transform
  for `L` at `z` is the transform for `L.flip` at `τ z`.
-/

public section

open MeasureTheory Module
open scoped ENNReal FourierTransform RealInnerProductSpace Real Pointwise

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Fourier change of variables under a real linear automorphism. The frequency transforms by
the adjoint of the inverse, and the scalar is the inverse absolute determinant. -/
theorem _root_.ContinuousLinearEquiv.fourier_comp (A : E ≃L[ℝ] E) (f : E → F) (y : E) :
    𝓕 (f ∘ A) y = |A.toLinearEquiv.toLinearMap.det|⁻¹ •
      𝓕 f (ContinuousLinearMap.adjoint (A.symm : E →L[ℝ] E) y) := by
  have hinner (x : E) :
      ⟪A x, ContinuousLinearMap.adjoint (A.symm : E →L[ℝ] E) y⟫ = ⟪x, y⟫ := by
    simp [ContinuousLinearMap.adjoint_inner_right]
  simp only [Real.fourier_eq, Function.comp_apply]
  simp_rw [← hinner]
  have h := Measure.integral_comp_linearMap volume
    (fun x ↦ 𝐞 (-⟪x, ContinuousLinearMap.adjoint (A.symm : E →L[ℝ] E) y⟫) • f x)
    A.toLinearEquiv.toLinearMap
  simpa only [LinearEquiv.coe_toLinearMap, ContinuousLinearEquiv.coe_toLinearEquiv] using h

/-- The inverse Fourier transform has the same linear change-of-variables law. -/
theorem _root_.ContinuousLinearEquiv.fourierInv_comp (A : E ≃L[ℝ] E) (f : E → F) (y : E) :
    𝓕⁻ (f ∘ A) y = |A.toLinearEquiv.toLinearMap.det|⁻¹ •
      𝓕⁻ f (ContinuousLinearMap.adjoint (A.symm : E →L[ℝ] E) y) := by
  simp only [Real.fourierInv_eq_fourier_neg, A.fourier_comp, map_neg]

/-- The Fourier transform of a radial function is radial. -/
theorem _root_.Function.IsRadial.fourier {f : E → F} (hf : f.IsRadial) : (𝓕 f).IsRadial :=
  (Function.isRadial_iff_comp_linearIsometryEquiv _).mpr fun A ↦ funext fun x ↦ by
    rw [Function.comp_apply, ← Real.fourier_comp_linearIsometry A f x,
      (Function.isRadial_iff_comp_linearIsometryEquiv f).mp hf A]

/-- The inverse Fourier transform of a radial function is radial. -/
theorem _root_.Function.IsRadial.fourierInv {f : E → F} (hf : f.IsRadial) : (𝓕⁻ f).IsRadial := by
  intro x y hxy
  simpa only [Real.fourierInv_eq_fourier_neg] using hf.fourier (by simpa only [norm_neg] using hxy)

/-- The inverse Fourier transform after a linear change of coordinates, as a function:
precompose by the inverse adjoint and multiply by the inverse absolute determinant. -/
theorem _root_.ContinuousLinearEquiv.fourierInv_comp_eq_smul_comp_adjointEquiv
    (A : E ≃L[ℝ] E) (f : E → F) :
    𝓕⁻ (f ∘ A) = |LinearMap.det (A : E →ₗ[ℝ] E)|⁻¹ •
      (𝓕⁻ f ∘ A.symm.adjointEquiv) := by
  ext x
  simp only [A.fourierInv_comp, Pi.smul_apply, Function.comp_apply,
    ContinuousLinearEquiv.adjointEquiv_apply]

/-- Composing frequency data with a real linear automorphism multiplies the inverse Fourier
`Lᵖ` seminorm by `|det A| ^ (1 / p - 1)`. This holds for arbitrary complex normed fibres and
both extended endpoints, using `(1 / p).toReal = 0` at `p = 0` and `p = ∞`. -/
theorem _root_.ContinuousLinearEquiv.eLpNorm_fourierInv_comp (A : E ≃L[ℝ] E)
    (f : E → F) (p : ℝ≥0∞) :
    eLpNorm (𝓕⁻ (f ∘ A)) p volume =
      ENNReal.ofReal (|LinearMap.det (A : E →ₗ[ℝ] E)| ^ ((1 / p).toReal - 1)) *
        eLpNorm (𝓕⁻ f) p volume := by
  have hdet : LinearMap.det (A : E →ₗ[ℝ] E) ≠ 0 :=
    (LinearEquiv.isUnit_det' A.toLinearEquiv).ne_zero
  have hsym : LinearMap.det (A.symm : E →ₗ[ℝ] E) =
      (LinearMap.det (A : E →ₗ[ℝ] E))⁻¹ := LinearEquiv.det_coe_symm A.toLinearEquiv
  rw [A.fourierInv_comp_eq_smul_comp_adjointEquiv, eLpNorm_const_smul,
    Measure.eLpNorm_comp_continuousLinearEquiv, ← mul_assoc]
  congr 1
  simp only [ContinuousLinearEquiv.det_adjointEquiv, star_trivial, hsym, inv_inv]
  rw [← ofReal_norm, norm_inv, Real.norm_eq_abs, abs_abs,
    ENNReal.ofReal_rpow_of_pos (abs_pos.2 hdet),
    ← ENNReal.ofReal_mul (inv_nonneg.2 (abs_nonneg _))]
  congr 1
  simp only [Real.rpow_sub_one (abs_ne_zero.2 hdet), div_eq_mul_inv]
  ring

/-- **Fourier transform of a dilation**: `𝓕 (f (c • ·)) y = |c ^ n|⁻¹ • 𝓕 f (c⁻¹ • y)`, where
`n` is the dimension. For `c = 0` both sides vanish, or agree trivially in dimension zero. -/
theorem fourier_comp_smul (f : E → F) (c : ℝ) (y : E) :
    𝓕 (fun x ↦ f (c • x)) y = |c ^ finrank ℝ E|⁻¹ • 𝓕 f (c⁻¹ • y) := by
  rcases eq_or_ne c 0 with rfl | hc
  · rcases subsingleton_or_nontrivial E with hE | hE
    · simp [Real.fourier_eq, Subsingleton.eq_zero, finrank_zero_of_subsingleton]
    · have hn : finrank ℝ E ≠ 0 := (finrank_pos (R := ℝ) (M := E)).ne'
      simp only [Real.fourier_eq, zero_pow hn, abs_zero, inv_zero, zero_smul]
      rcases eq_or_ne (f 0) 0 with h0 | h0
      · simp [h0]
      refine integral_undef fun hi ↦ ?_
      -- The norm of the integrand is the nonzero constant `‖f 0‖`, which is not integrable for
      -- the infinite measure `volume`.
      have : IsFiniteMeasure (volume : Measure E) :=
        (integrable_const_iff_isFiniteMeasure (norm_ne_zero_iff.2 h0)).1 (by simpa using hi.norm)
      exact measure_ne_top (volume : Measure E) Set.univ (measure_univ_of_isAddLeftInvariant _)
  · have hinner (x : E) : ⟪x, y⟫ = ⟪c • x, c⁻¹ • y⟫ := by
      rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
    simp only [Real.fourier_eq]
    simp_rw [hinner]
    rw [Measure.integral_comp_smul volume (fun x ↦ 𝐞 (-⟪x, c⁻¹ • y⟫) • f x), abs_inv]

/-- **Fourier transform of a constant**: on a nonzero space a constant function is not integrable
unless it vanishes, so its Fourier transform vanishes. -/
@[simp]
theorem fourier_const [Nontrivial E] (c : F) : 𝓕 (fun _ : E ↦ c) = 0 := by
  ext y
  simpa [zero_pow finrank_pos.ne'] using fourier_comp_smul (fun _ : E ↦ c) 0 y

/-- **Frequencies of a dilation**: for `c ≠ 0`, the Fourier transform of `f (c • ·)` is supported
on the dilate `c • support (𝓕 f)` of the support of `𝓕 f`. -/
theorem support_fourier_comp_smul (f : E → F) {c : ℝ} (hc : c ≠ 0) :
    Function.support (𝓕 (fun x ↦ f (c • x))) = c • Function.support (𝓕 f) := by
  ext y
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hc, Function.mem_support, Function.mem_support,
    fourier_comp_smul f, smul_ne_zero_iff_right (by simp [hc])]

/-- **Inverse Fourier transform of a dilation**:
`𝓕⁻ (f (c • ·)) y = |c ^ n|⁻¹ • 𝓕⁻ f (c⁻¹ • y)`, where `n` is the dimension. -/
theorem fourierInv_comp_smul (f : E → F) (c : ℝ) (y : E) :
    𝓕⁻ (fun x ↦ f (c • x)) y = |c ^ finrank ℝ E|⁻¹ • 𝓕⁻ f (c⁻¹ • y) := by
  simp only [Real.fourierInv_eq_fourier_neg, fourier_comp_smul f, smul_neg]

/-- **Inverse Fourier transform of a constant**: on a nonzero space the inverse Fourier transform
of a constant vanishes. -/
@[simp]
theorem fourierInv_const [Nontrivial E] (c : F) : 𝓕⁻ (fun _ : E ↦ c) = 0 := by
  ext y
  simpa [zero_pow finrank_pos.ne'] using fourierInv_comp_smul (fun _ : E ↦ c) 0 y

/-- Composing frequency data with a nonzero dilation rescales the inverse Fourier `Lᵖ`
seminorm by `|c| ^ (dim E / p - dim E)`. This includes negative dilations and both extended
endpoints, with `p.toReal = 0` at `p = ∞`. -/
theorem eLpNorm_fourierInv_comp_smul (f : E → F) {c : ℝ} (hc : c ≠ 0) (p : ℝ≥0∞) :
    eLpNorm (𝓕⁻ fun ξ ↦ f (c • ξ)) p volume =
      ENNReal.ofReal (|c| ^ ((finrank ℝ E : ℝ) / p.toReal - finrank ℝ E)) *
        eLpNorm (𝓕⁻ f) p volume := by
  have h : (𝓕⁻ fun ξ ↦ f (c • ξ)) =
      |c ^ finrank ℝ E|⁻¹ • fun x ↦ 𝓕⁻ f (c⁻¹ • x) :=
    funext (fourierInv_comp_smul f c)
  rw [h, eLpNorm_const_smul, Measure.eLpNorm_comp_inv_smul volume _ hc, ← mul_assoc,
    ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
  congr 2
  simp only [Real.rpow_sub (abs_pos.2 hc), Real.rpow_natCast, norm_inv, Real.norm_eq_abs,
    abs_abs, abs_pow, div_eq_mul_inv]
  ring

/-- **Fourier transform of a normalized dilation**: for `c > 0`, the `L¹`-normalized dilation
`c⁻ⁿ f (c⁻¹ • ·)` has Fourier transform `𝓕 f (c • ·)`, where `n` is the dimension. -/
theorem fourier_inv_pow_finrank_smul_comp_inv_smul (f : E → F) {c : ℝ} (hc : 0 < c) (y : E) :
    𝓕 (fun x ↦ (c ^ finrank ℝ E)⁻¹ • f (c⁻¹ • x)) y = 𝓕 f (c • y) := by
  have hcn : 0 < c ^ finrank ℝ E := pow_pos hc _
  -- The real normalization is a complex scalar, which commutes with `𝓕`.
  have h : (fun x ↦ (c ^ finrank ℝ E)⁻¹ • f (c⁻¹ • x)) =
      (((c ^ finrank ℝ E)⁻¹ : ℝ) : ℂ) • fun x ↦ f (c⁻¹ • x) := by
    funext x
    rw [Pi.smul_apply, Complex.coe_smul]
  rw [h, Real.fourier_const_smul, Pi.smul_apply, fourier_comp_smul, inv_inv, inv_pow, abs_inv,
    inv_inv, abs_of_pos hcn, Complex.coe_smul, smul_smul, inv_mul_cancel₀ hcn.ne', one_smul]

/-- **Inverse Fourier transform of a normalized dilation**: for `c > 0`, the `L¹`-normalized
dilation `c⁻ⁿ f (c⁻¹ • ·)` has inverse Fourier transform `𝓕⁻ f (c • ·)`, where `n` is the
dimension. -/
theorem fourierInv_inv_pow_finrank_smul_comp_inv_smul (f : E → F) {c : ℝ} (hc : 0 < c) (y : E) :
    𝓕⁻ (fun x ↦ (c ^ finrank ℝ E)⁻¹ • f (c⁻¹ • x)) y = 𝓕⁻ f (c • y) := by
  simp only [Real.fourierInv_eq_fourier_neg, fourier_inv_pow_finrank_smul_comp_inv_smul f hc,
    smul_neg]

/-- Dilating a function by `c ≠ 0` multiplies the moment of order `s` of its inverse Fourier
transform by `|c| ^ s`: `∫ ‖y‖ ^ s ‖𝓕⁻ (f (c • ·)) y‖ = |c| ^ s ∫ ‖y‖ ^ s ‖𝓕⁻ f y‖`, for every
real `s`. -/
theorem integral_norm_rpow_mul_norm_fourierInv_comp_smul (f : E → F) (s : ℝ) {c : ℝ}
    (hc : c ≠ 0) :
    ∫ y, ‖y‖ ^ s * ‖𝓕⁻ (fun x ↦ f (c • x)) y‖ = |c| ^ s * ∫ y, ‖y‖ ^ s * ‖𝓕⁻ f y‖ := by
  have hc' : |c ^ finrank ℝ E| ≠ 0 := abs_ne_zero.2 (pow_ne_zero _ hc)
  have hcs : |c| ^ s ≠ 0 := (Real.rpow_pos_of_pos (abs_pos.2 hc) s).ne'
  have h (y : E) : ‖y‖ ^ s * ‖𝓕⁻ (fun x ↦ f (c • x)) y‖ =
      (|c ^ finrank ℝ E|⁻¹ * |c| ^ s) * (‖c⁻¹ • y‖ ^ s * ‖𝓕⁻ f (c⁻¹ • y)‖) := by
    simp (disch := positivity) only [fourierInv_comp_smul f, norm_smul, norm_inv,
      Real.norm_eq_abs, abs_abs, Real.mul_rpow, Real.inv_rpow]
    field_simp
  simp_rw [h]
  rw [integral_const_mul, Measure.integral_comp_inv_smul volume (fun y ↦ ‖y‖ ^ s * ‖𝓕⁻ f y‖),
    smul_eq_mul]
  field_simp

/-- Dilating a function by `c ≠ 0` multiplies the `k`-th moment of its inverse Fourier transform
by `|c| ^ k`: `∫ ‖y‖ ^ k ‖𝓕⁻ (f (c • ·)) y‖ = |c| ^ k ∫ ‖y‖ ^ k ‖𝓕⁻ f y‖`. -/
theorem integral_norm_pow_mul_norm_fourierInv_comp_smul (f : E → F) (k : ℕ) {c : ℝ}
    (hc : c ≠ 0) :
    ∫ y, ‖y‖ ^ k * ‖𝓕⁻ (fun x ↦ f (c • x)) y‖ = |c| ^ k * ∫ y, ‖y‖ ^ k * ‖𝓕⁻ f y‖ := by
  simpa only [Real.rpow_natCast] using integral_norm_rpow_mul_norm_fourierInv_comp_smul f k hc

/-- Dilating a function by `c ≠ 0` does not change the `L¹` norm of its inverse Fourier transform:
`∫ ‖𝓕⁻ (f (c • ·))‖ = ∫ ‖𝓕⁻ f‖`. -/
theorem integral_norm_fourierInv_comp_smul (f : E → F) {c : ℝ} (hc : c ≠ 0) :
    ∫ y, ‖𝓕⁻ (fun x ↦ f (c • x)) y‖ = ∫ y, ‖𝓕⁻ f y‖ := by
  simpa using integral_norm_pow_mul_norm_fourierInv_comp_smul f 0 hc

/-- **Dilating a function rescales the `Lʳ` norm of its Fourier transform:** for `R > 0`, the
Fourier transform of `x ↦ g (R⁻¹ • x)` has `Lʳ` norm `R ^ (n - n / r)` times that of `𝓕 g`, where
`n` is the dimension. -/
theorem eLpNorm_fourier_comp_inv_smul (g : E → F) {R : ℝ} (hR : 0 < R) (r : ℝ≥0∞) :
    eLpNorm (𝓕 fun x ↦ g (R⁻¹ • x)) r volume =
      ENNReal.ofReal (R ^ ((finrank ℝ E : ℝ) - finrank ℝ E / r.toReal)) *
        eLpNorm (𝓕 g) r volume := by
  have h : (𝓕 fun x ↦ g (R⁻¹ • x)) = (R ^ finrank ℝ E : ℝ) • fun ξ ↦ 𝓕 g ((R⁻¹)⁻¹ • ξ) := by
    ext ξ
    simp [fourier_comp_smul g, abs_of_pos hR]
  rw [h, eLpNorm_const_smul, Measure.eLpNorm_comp_inv_smul volume _ (inv_ne_zero hR.ne'),
    ← mul_assoc]
  congr 1
  -- The scalar factor: `‖R ^ n‖ₑ * |R⁻¹| ^ (n / r) = R ^ (n - n / r)`.
  rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
  congr 1
  simp [Real.rpow_sub hR, abs_of_pos hR, Real.inv_rpow hR.le, div_eq_mul_inv]

/-- **Fourier bounds are dilation invariant.** For conjugate exponents `p` and `q`, the bound
`‖𝓕 g‖_q ≤ A ‖g‖_p` passes to the dilations `g (R⁻¹ • ·)`, `R > 0`: both sides are multiplied by
`R ^ (n / p)`, where `n` is the dimension. -/
theorem eLpNorm_fourier_comp_inv_smul_le {p q : ℝ≥0∞} [p.HolderConjugate q] {A : ℝ≥0∞}
    {g : E → F} {R : ℝ} (hR : 0 < R) (hg : eLpNorm (𝓕 g) q volume ≤ A * eLpNorm g p volume) :
    eLpNorm (𝓕 fun x ↦ g (R⁻¹ • x)) q volume ≤ A * eLpNorm (fun x ↦ g (R⁻¹ • x)) p volume := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le (ENNReal.HolderConjugate.one_le q p)).ne'
  -- For conjugate exponents, `n - n / q = n / p`.
  have hexp : ((finrank ℝ E : ℝ) - finrank ℝ E / q.toReal) = finrank ℝ E / p.toReal := by
    have h2 : (p⁻¹).toReal + (q⁻¹).toReal = 1 := by
      rw [← ENNReal.toReal_add (ENNReal.inv_ne_top.2 (zero_lt_one.trans_le
        (ENNReal.HolderConjugate.one_le p q)).ne') (ENNReal.inv_ne_top.2 hq0),
        ENNReal.HolderConjugate.inv_add_inv_eq_one p q, ENNReal.toReal_one]
    rw [ENNReal.toReal_inv, ENNReal.toReal_inv] at h2
    rw [div_eq_mul_inv, div_eq_mul_inv]
    linear_combination (-(finrank ℝ E : ℝ)) * h2
  rw [eLpNorm_fourier_comp_inv_smul _ hR, Measure.eLpNorm_comp_inv_smul volume _ hR.ne',
    abs_of_pos hR, hexp, mul_left_comm]
  exact mul_le_mul_right hg _

/-- **Dilating a function rescales the `Lʳ` norm of its inverse Fourier transform:** for `R > 0`,
the inverse Fourier transform of `ξ ↦ g (R⁻¹ • ξ)` has `Lʳ` norm `R ^ (n - n / r)` times that of
`𝓕⁻ g`, where `n` is the dimension. -/
theorem eLpNorm_fourierInv_comp_inv_smul (g : E → F) {R : ℝ} (hR : 0 < R) (r : ℝ≥0∞) :
    eLpNorm (𝓕⁻ fun ξ ↦ g (R⁻¹ • ξ)) r volume =
      ENNReal.ofReal (R ^ ((finrank ℝ E : ℝ) - finrank ℝ E / r.toReal)) *
        eLpNorm (𝓕⁻ g) r volume := by
  rw [eLpNorm_fourierInv_comp_smul g (inv_ne_zero hR.ne') r, abs_inv, abs_of_pos hR,
    ← Real.rpow_neg_eq_inv_rpow, neg_sub]

/-! ### Translation -/

/-- **Fourier transform of a translate**: translation becomes modulation,
`𝓕 (f (· - a)) ξ = 𝐞 (-⟪a, ξ⟫) • 𝓕 f ξ`. -/
theorem fourier_comp_sub_const (f : E → F) (a ξ : E) :
    𝓕 (fun x ↦ f (x - a)) ξ = 𝐞 (-⟪a, ξ⟫) • 𝓕 f ξ := by
  -- On functions, `𝓕` is the Fourier integral for the pairing `innerₗ E`.
  have h := congrFun (VectorFourier.fourierIntegral_comp_add_right 𝐞 volume (innerₗ E) f (-a)) ξ
  simp only [Function.comp_def, ← sub_eq_add_neg, map_neg, LinearMap.neg_apply,
    innerₗ_apply_apply] at h
  exact h

/-- **Fourier transform of an increment**: for integrable `f`, the Fourier transform of
`x ↦ f (x + h) - f x` at `ξ` is `(𝐞 ⟪h, ξ⟫ - 1) • 𝓕 f ξ`. -/
theorem _root_.MeasureTheory.Integrable.fourier_comp_add_right_sub {f : E → F} (hf : Integrable f)
    (h ξ : E) : 𝓕 (fun x ↦ f (x + h) - f x) ξ = ((𝐞 ⟪h, ξ⟫ : ℂ) - 1) • 𝓕 f ξ := by
  have ht := fourier_comp_sub_const f (-h) ξ
  simp only [sub_neg_eq_add, inner_neg_left, neg_neg] at ht
  have hs := congrFun ((hf.comp_add_right h).fourier_sub hf) ξ
  simp only [Pi.sub_apply, ht] at hs
  rw [sub_smul, one_smul, ← Circle.smul_def]
  exact hs

/-- **Inverse Fourier transform of a translate**: translation becomes modulation,
`𝓕⁻ (f (· - a)) x = 𝐞 ⟪a, x⟫ • 𝓕⁻ f x`. -/
theorem fourierInv_comp_sub_const (f : E → F) (a x : E) :
    𝓕⁻ (fun ξ ↦ f (ξ - a)) x = 𝐞 ⟪a, x⟫ • 𝓕⁻ f x := by
  rw [Real.fourierInv_eq_fourier_neg, Real.fourierInv_eq_fourier_neg, fourier_comp_sub_const,
    inner_neg_right, neg_neg]

/-- Translating frequency data preserves every inverse Fourier `Lᵖ` seminorm, since the
inverse transform is multiplied by a character of modulus one. -/
theorem eLpNorm_fourierInv_comp_sub_const (f : E → F) (a : E) (p : ℝ≥0∞) :
    eLpNorm (𝓕⁻ fun ξ ↦ f (ξ - a)) p volume = eLpNorm (𝓕⁻ f) p volume := by
  by_cases hf : Integrable f
  · exact eLpNorm_congr_norm_ae (hf.comp_sub_right a).continuous_fourierInv.aestronglyMeasurable
      hf.continuous_fourierInv.aestronglyMeasurable
      (.of_forall fun x ↦ by rw [fourierInv_comp_sub_const, Circle.norm_smul])
  · have hfa : ¬Integrable (fun ξ ↦ f (ξ - a)) := by
      intro h
      exact hf (by simpa using h.comp_add_right a)
    simp [Real.fourierInv_eq_zero_of_not_integrable hf,
      Real.fourierInv_eq_zero_of_not_integrable hfa]

/-- An invertible affine change of frequency coordinates preserves membership of the inverse
Fourier transform in `Lᵖ`, including finite-measure support at exponent zero. No integrability
of the frequency datum is required. -/
theorem _root_.MeasureTheory.MemLp.fourierInv_comp_affine {f : E → F} {p : ℝ≥0∞}
    (hf : MemLp (𝓕⁻ f) p volume) (A : E ≃L[ℝ] E) (b : E) :
    MemLp (𝓕⁻ fun ξ ↦ f (A ξ + b)) p volume := by
  have hphase : Continuous fun x : E ↦ 𝐞 ⟪-b, x⟫ := by fun_prop
  have ht : MemLp (𝓕⁻ fun ξ ↦ f (ξ + b)) p volume := by
    have heq : (𝓕⁻ fun ξ ↦ f (ξ + b)) = fun x ↦ 𝐞 ⟪-b, x⟫ • 𝓕⁻ f x := by
      simpa only [sub_neg_eq_add] using funext (fourierInv_comp_sub_const f (-b))
    rw [heq]
    exact hf.congr_norm (hphase.aestronglyMeasurable.smul hf.aestronglyMeasurable)
      (.of_forall fun x ↦ (Circle.norm_smul _ _).symm)
  -- Expose the linear precomposition so the function-valued transform formula can rewrite it.
  rw [show (fun ξ ↦ f (A ξ + b)) = (fun ξ ↦ f (ξ + b)) ∘ A from rfl,
    A.fourierInv_comp_eq_smul_comp_adjointEquiv]
  exact (ht.comp_continuousLinearEquiv A.symm.adjointEquiv).const_smul _

/-- Translating and dilating frequency data by `ξ ↦ R⁻¹ • (ξ - a)`, for `R > 0`,
multiplies the `Lʳ` norm of its inverse Fourier transform by `R ^ (n - n / r)`, where `n` is
the dimension. -/
theorem eLpNorm_fourierInv_comp_inv_smul_sub (g : E → F) (a : E)
    {R : ℝ} (hR : 0 < R) (r : ℝ≥0∞) :
    eLpNorm (𝓕⁻ fun ξ ↦ g (R⁻¹ • (ξ - a))) r volume =
      ENNReal.ofReal (R ^ ((finrank ℝ E : ℝ) - finrank ℝ E / r.toReal)) *
        eLpNorm (𝓕⁻ g) r volume := by
  rw [funext (fourierInv_comp_sub_const (fun ξ ↦ g (R⁻¹ • ξ)) a)]
  have hc : Continuous (𝓕⁻ fun ξ ↦ g (R⁻¹ • ξ)) := by
    by_cases hg : Integrable (fun ξ ↦ g (R⁻¹ • ξ))
    · exact hg.continuous_fourierInv
    · rw [Real.fourierInv_eq_zero_of_not_integrable hg]
      exact continuous_const
  have hchar : Continuous (fun z : E ↦ 𝐞 ⟪a, z⟫) := by fun_prop
  exact (eLpNorm_congr_norm_ae (hchar.smul hc).aestronglyMeasurable
    hc.aestronglyMeasurable (ae_of_all _ fun z ↦ Circle.norm_smul _ _)).trans
    (eLpNorm_fourierInv_comp_inv_smul g hR r)

/-- Translating a function does not change the `L¹` norm of its inverse Fourier transform:
`∫ ‖𝓕⁻ (f (· - a))‖ = ∫ ‖𝓕⁻ f‖`. -/
theorem integral_norm_fourierInv_comp_sub_const (f : E → F) (a : E) :
    ∫ y, ‖𝓕⁻ (fun ξ ↦ f (ξ - a)) y‖ = ∫ y, ‖𝓕⁻ f y‖ := by
  simp_rw [fourierInv_comp_sub_const, Circle.norm_smul]

/-- **Fourier transform of a translated dilation**: the function `ξ ↦ f (R⁻¹ • (ξ - a))`, which
lives at scale `|R|` about `a`, has Fourier transform `x ↦ 𝐞 (-⟪a, x⟫) • |R| ^ n • 𝓕 f (R • x)`,
where `n` is the dimension. For `R = 0` both sides are the junk value of `fourier_comp_smul`. -/
theorem fourier_comp_inv_smul_sub (f : E → F) (a : E) (R : ℝ) (x : E) :
    𝓕 (fun ξ ↦ f (R⁻¹ • (ξ - a))) x = 𝐞 (-⟪a, x⟫) • |R| ^ finrank ℝ E • 𝓕 f (R • x) := by
  rw [fourier_comp_sub_const (fun ξ ↦ f (R⁻¹ • ξ)) a x, fourier_comp_smul, inv_inv, inv_pow,
    abs_inv, inv_inv, abs_pow]

/-- The moment of order `s` of the Fourier transform of the translated dilation
`ξ ↦ f (R⁻¹ • (ξ - a))`, `R ≠ 0`, is `|R| ^ n |R| ^ (-s)` times that of `𝓕 f` at `R • x`,
pointwise. -/
private theorem norm_rpow_mul_norm_fourier_comp_inv_smul_sub (f : E → F) (a : E) (s : ℝ) {R : ℝ}
    (hR : R ≠ 0) (x : E) :
    ‖x‖ ^ s * ‖𝓕 (fun ξ ↦ f (R⁻¹ • (ξ - a))) x‖ =
      |R| ^ finrank ℝ E * (|R| ^ s)⁻¹ * (‖R • x‖ ^ s * ‖𝓕 f (R • x)‖) := by
  have hRs : |R| ^ s ≠ 0 := (Real.rpow_pos_of_pos (abs_pos.2 hR) s).ne'
  rw [fourier_comp_inv_smul_sub f a R, Circle.norm_smul, norm_smul, norm_smul,
    Real.norm_of_nonneg (pow_nonneg (abs_nonneg R) _), Real.norm_eq_abs R,
    Real.mul_rpow (abs_nonneg R) (norm_nonneg x)]
  field_simp

/-- For `R ≠ 0`, the moment `x ↦ ‖x‖ ^ s ‖𝓕 (f (R⁻¹ • (· - a))) x‖` of real order `s` of the
Fourier transform of a translated dilation is integrable exactly when the moment of `𝓕 f` is. -/
theorem integrable_norm_rpow_mul_norm_fourier_comp_inv_smul_sub_iff (f : E → F) (a : E) (s : ℝ)
    {R : ℝ} (hR : R ≠ 0) :
    Integrable (fun x ↦ ‖x‖ ^ s * ‖𝓕 (fun ξ ↦ f (R⁻¹ • (ξ - a))) x‖) ↔
      Integrable (fun y : E ↦ ‖y‖ ^ s * ‖𝓕 f y‖) := by
  simp_rw [norm_rpow_mul_norm_fourier_comp_inv_smul_sub f a s hR]
  rw [integrable_const_mul_iff (IsUnit.mk0 _ (by positivity)),
    integrable_comp_smul_iff volume (fun y : E ↦ ‖y‖ ^ s * ‖𝓕 f y‖) hR]

/-- For `R ≠ 0`, the moment `x ↦ ‖x‖ ^ k ‖𝓕 (f (R⁻¹ • (· - a))) x‖` of the Fourier transform of a
translated dilation is integrable exactly when the moment of `𝓕 f` is. -/
theorem integrable_norm_pow_mul_norm_fourier_comp_inv_smul_sub_iff (f : E → F) (a : E) (k : ℕ)
    {R : ℝ} (hR : R ≠ 0) :
    Integrable (fun x ↦ ‖x‖ ^ k * ‖𝓕 (fun ξ ↦ f (R⁻¹ • (ξ - a))) x‖) ↔
      Integrable (fun y : E ↦ ‖y‖ ^ k * ‖𝓕 f y‖) := by
  simpa only [Real.rpow_natCast] using
    integrable_norm_rpow_mul_norm_fourier_comp_inv_smul_sub_iff f a k hR

/-- **Moments of the Fourier transform of a translated dilation**: for `R ≠ 0` and every real `s`,
`∫ ‖x‖ ^ s ‖𝓕 (f (R⁻¹ • (· - a))) x‖ dx = |R| ^ (-s) ∫ ‖y‖ ^ s ‖𝓕 f y‖ dy`. The translation only
modulates the transform, and the dilation concentrates it at scale `|R|⁻¹`. -/
theorem integral_norm_rpow_mul_norm_fourier_comp_inv_smul_sub (f : E → F) (a : E) (s : ℝ)
    {R : ℝ} (hR : R ≠ 0) :
    ∫ x, ‖x‖ ^ s * ‖𝓕 (fun ξ ↦ f (R⁻¹ • (ξ - a))) x‖ =
      (|R| ^ s)⁻¹ * ∫ y, ‖y‖ ^ s * ‖𝓕 f y‖ := by
  have hRn : |R| ^ finrank ℝ E ≠ 0 := pow_ne_zero _ (abs_ne_zero.2 hR)
  simp_rw [norm_rpow_mul_norm_fourier_comp_inv_smul_sub f a s hR]
  rw [integral_const_mul, Measure.integral_comp_smul volume (fun y : E ↦ ‖y‖ ^ s * ‖𝓕 f y‖),
    smul_eq_mul, abs_inv, abs_pow]
  field_simp

/-- **Moments of the Fourier transform of a translated dilation**: for `R ≠ 0`,
`∫ ‖x‖ ^ k ‖𝓕 (f (R⁻¹ • (· - a))) x‖ dx = |R| ^ (-k) ∫ ‖y‖ ^ k ‖𝓕 f y‖ dy`. -/
theorem integral_norm_pow_mul_norm_fourier_comp_inv_smul_sub (f : E → F) (a : E) (k : ℕ)
    {R : ℝ} (hR : R ≠ 0) :
    ∫ x, ‖x‖ ^ k * ‖𝓕 (fun ξ ↦ f (R⁻¹ • (ξ - a))) x‖ =
      (|R| ^ k)⁻¹ * ∫ y, ‖y‖ ^ k * ‖𝓕 f y‖ := by
  simpa only [Real.rpow_natCast] using
    integral_norm_rpow_mul_norm_fourier_comp_inv_smul_sub f a k hR

/-- **Frequencies of a translate**: translating a function does not change the support of its
Fourier transform. -/
theorem support_fourier_comp_sub_const (f : E → F) (a : E) :
    Function.support (𝓕 (fun x ↦ f (x - a))) = Function.support (𝓕 f) := by
  ext ξ
  rw [Function.mem_support, Function.mem_support, fourier_comp_sub_const,
    Circle.smul_def, smul_ne_zero_iff_right (Circle.coe_ne_zero _)]

/-! ### Translation in frequency -/

/-- **Modulation**: multiplying by the character `𝐞 ⟪·, c⟫` translates the Fourier transform,
`𝓕 (𝐞 ⟪·, c⟫ • f) ζ = 𝓕 f (ζ - c)`. -/
theorem fourier_fourierChar_smul (f : E → F) (c ζ : E) :
    𝓕 (fun y ↦ 𝐞 ⟪y, c⟫ • f y) ζ = 𝓕 f (ζ - c) :=
  -- On functions, `𝓕` is the Fourier integral for the pairing `innerₗ E`.
  congrFun (VectorFourier.fourierIntegral_char_smul 𝐞 volume (innerₗ E) f c) ζ

/-- **Modulation and the inverse transform**: multiplying a function by the character `𝐞 ⟪·, c⟫`
translates its inverse Fourier transform by `-c`, `𝓕⁻ (𝐞 ⟪·, c⟫ • f) x = 𝓕⁻ f (x + c)`. -/
theorem fourierInv_fourierChar_smul (f : E → F) (c x : E) :
    𝓕⁻ (fun ξ ↦ 𝐞 ⟪ξ, c⟫ • f ξ) x = 𝓕⁻ f (x + c) := by
  rw [Real.fourierInv_eq_fourier_neg, fourier_fourierChar_smul, Real.fourierInv_eq_fourier_neg,
    neg_add']

/-- The Fourier transform of a scalar function times a constant vector:
`𝓕 (f · • v) w = 𝓕 f w • v`. -/
theorem fourier_smul_const [CompleteSpace F] (f : E → ℂ) (v : F) (w : E) :
    𝓕 (fun z ↦ f z • v) w = 𝓕 f w • v := by
  simp only [Real.fourier_eq, ← smul_assoc]
  exact integral_smul_const _ v

/-- The inverse Fourier transform of a scalar function times a constant vector:
`𝓕⁻ (f · • v) x = 𝓕⁻ f x • v`. -/
theorem fourierInv_smul_const [CompleteSpace F] (f : E → ℂ) (v : F) (x : E) :
    𝓕⁻ (fun ξ ↦ f ξ • v) x = 𝓕⁻ f x • v := by
  simpa only [Real.fourierInv_eq_fourier_neg] using fourier_smul_const f v (-x)

/-- The Fourier transform of a finite sum `∑ i ∈ s, f i · • v i` of integrable scalar functions
times constant vectors: `𝓕 (∑ i ∈ s, f i · • v i) w = ∑ i ∈ s, 𝓕 (f i) w • v i`. -/
theorem fourier_sum_smul_const [CompleteSpace F] {ι : Type*} (s : Finset ι) {f : ι → E → ℂ}
    (hf : ∀ i ∈ s, Integrable (f i)) (v : ι → F) (w : E) :
    𝓕 (fun z ↦ ∑ i ∈ s, f i z • v i) w = ∑ i ∈ s, 𝓕 (f i) w • v i := by
  simp only [Real.fourier_eq, Finset.smul_sum]
  rw [integral_finsetSum s fun i hi ↦
    (Real.fourierIntegral_convergent_iff w).2 ((hf i hi).smul_const (v i))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Real.fourier_eq, fourier_smul_const, Real.fourier_eq]

/-- Modulating the reflected and rescaled kernel `x ↦ f (t - c • x)` shifts the frequency
before the change of scale. The formula also holds at zero scale by `fourier_comp_smul`. -/
theorem fourier_fourierChar_smul_comp_const_sub_smul (f : E → F) (c : ℝ) (t a y : E) :
    𝓕 (fun x ↦ 𝐞 ⟪x, a⟫ • f (t - c • x)) y =
      |c ^ finrank ℝ E|⁻¹ • 𝐞 ⟪t, c⁻¹ • (a - y)⟫ • 𝓕 f (c⁻¹ • (a - y)) := by
  have harg (x : E) : t - c • x = (-c) • x - -t := by
    module
  have hfreq : (-c)⁻¹ • (y - a) = c⁻¹ • (a - y) := by
    rw [inv_neg]
    module
  rw [fourier_fourierChar_smul]
  simp_rw [harg]
  rw [fourier_comp_smul (fun x ↦ f (x - -t)), hfreq, fourier_comp_sub_const f]
  simp [abs_pow]

/-! ### Complex conjugation -/

/-- A continuous conjugate-linear involution on the values conjugates and reflects the
frequency datum in the inverse Fourier integral. No integrability assumption is needed. -/
theorem _root_.Real.star_fourierInv_apply [StarAddMonoid F] [ContinuousStar F]
    [StarModule ℂ F] (v : E → F) (x : E) :
    star (𝓕⁻ v x) = 𝓕⁻ (fun ξ ↦ star (v (-ξ))) x := by
  rw [Real.fourierInv_eq, Real.fourierInv_eq, ← integral_star, ← integral_neg_eq_self]
  congr 1
  ext ξ
  simp [Circle.smul_def, star_smul]

open ComplexConjugate in
/-- **The Fourier transform of a conjugate.** Conjugating the Fourier integral of `v` gives the
Fourier integral of `ξ ↦ conj (v (-ξ))`. -/
theorem _root_.Real.conj_fourier_apply (v : E → ℂ) (x : E) :
    conj (𝓕 v x) = 𝓕 (fun ξ ↦ conj (v (-ξ))) x := by
  rw [Real.fourier_eq', Real.fourier_eq', ← integral_conj, ← integral_neg_eq_self]
  congr 1
  ext ξ
  simp [← Complex.exp_conj, inner_neg_left, map_ofNat]

open ComplexConjugate in
/-- **The Fourier transform of a conjugate.** The Fourier integral of the conjugate `star v` at
`x` is the conjugate of the Fourier integral of `v` at `-x`. -/
theorem _root_.Real.fourier_star_apply (v : E → ℂ) (x : E) : 𝓕 (star v) x = conj (𝓕 v (-x)) := by
  have h : (fun ξ ↦ (fun η ↦ conj (v (-η))) (-ξ)) = star v := by
    ext ξ
    simp only [neg_neg, Pi.star_apply, starRingEnd_apply]
  rw [Real.conj_fourier_apply, ← Real.fourierInv_eq_fourier_neg,
    Real.fourierInv_eq_fourier_comp_neg, h]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The exponential `exp(i ⟪y, ξ⟫)` is the Fourier character `𝐞 ⟪y, ξ / 2π⟫`. -/
theorem exp_inner_mul_I_eq_fourierChar (y ξ : E) :
    Complex.exp (⟪y, ξ⟫ * Complex.I) = 𝐞 ⟪y, (2 * π)⁻¹ • ξ⟫ := by
  rw [Real.fourierChar_apply, inner_smul_right]
  congr 2
  push_cast
  field_simp

end TauCeti

/-! ### Rescaling the measure and changing the pairing -/

namespace VectorFourier

open scoped NNReal

section General

variable {𝕜 : Type*} [CommRing 𝕜] {V W U : Type*} [AddCommGroup V] [Module 𝕜 V]
  [MeasurableSpace V] [AddCommGroup W] [Module 𝕜 W] [AddCommGroup U] [Module 𝕜 U]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Rescaling the measure by `c` rescales the transform by `c`. -/
theorem fourierIntegral_smul_measure (e : AddChar 𝕜 Circle) (μ : Measure V)
    (L : V →ₗ[𝕜] W →ₗ[𝕜] 𝕜) (c : ℝ≥0) (f : V → E) :
    fourierIntegral e ((c : ℝ≥0∞) • μ) L f = (c : ℂ) • fourierIntegral e μ L f := by
  ext w
  rw [Pi.smul_apply, fourierIntegral, integral_smul_measure, ENNReal.coe_toReal, fourierIntegral,
    ← Complex.coe_smul]

/-- **Rescaling the measures by `c` multiplies the double transform by `c ^ 2`.** -/
theorem fourierIntegral_fourierIntegral_smul_measure [MeasurableSpace W] (e : AddChar 𝕜 Circle)
    (μ : Measure V) (ν : Measure W) (L : V →ₗ[𝕜] W →ₗ[𝕜] 𝕜) (L' : W →ₗ[𝕜] U →ₗ[𝕜] 𝕜)
    (c : ℝ≥0) (f : V → E) :
    fourierIntegral e ((c : ℝ≥0∞) • ν) L' (fourierIntegral e ((c : ℝ≥0∞) • μ) L f) =
      ((c : ℂ) ^ 2) • fourierIntegral e ν L' (fourierIntegral e μ L f) := by
  rw [fourierIntegral_smul_measure, fourierIntegral_smul_measure, fourierIntegral_const_smul,
    smul_smul, sq]

/-- For `c ≠ 0`, the transform for `c • μ` is integrable for `c • ν` exactly when the transform
for `μ` is integrable for `ν`. -/
theorem integrable_fourierIntegral_smul_measure_iff [MeasurableSpace W] (e : AddChar 𝕜 Circle)
    (μ : Measure V) (ν : Measure W) (L : V →ₗ[𝕜] W →ₗ[𝕜] 𝕜) {c : ℝ≥0} (hc : c ≠ 0) (f : V → E) :
    Integrable (fourierIntegral e ((c : ℝ≥0∞) • μ) L f) ((c : ℝ≥0∞) • ν) ↔
      Integrable (fourierIntegral e μ L f) ν := by
  rw [fourierIntegral_smul_measure, integrable_smul_measure (by simpa using hc) ENNReal.coe_ne_top,
    integrable_smul_iff (by exact_mod_cast hc)]

/-- Precomposing by a measurable embedding `g` with `μ.map g = c • μ` multiplies the
Fourier integral by `c.toReal` and changes frequency from `y` to `z` if `L (g x) z = L x y`
for all `x`. No integrability assumption is needed. -/
theorem fourierIntegral_comp_of_map_eq_smul (e : AddChar 𝕜 Circle) (μ : Measure V)
    (L : V →ₗ[𝕜] W →ₗ[𝕜] 𝕜) (f : V → E) {g : V → V} (hg : MeasurableEmbedding g)
    {c : ℝ≥0∞} (hμ : μ.map g = c • μ) {y z : W} (hL : ∀ x, L (g x) z = L x y) :
    fourierIntegral e μ L (f ∘ g) y = c.toReal • fourierIntegral e μ L f z := by
  unfold fourierIntegral
  rw [← integral_smul_measure, ← hμ, hg.integral_map]
  simp only [Function.comp_apply, hL]

omit [MeasurableSpace V] in
/-- The transposed pairing of `(x, y) ↦ L (A x) y` evaluates the transform for `L.flip` at
`A z`. -/
theorem fourierIntegral_flip_comp [MeasurableSpace W] (e : AddChar 𝕜 Circle) (ν : Measure W)
    (L : V →ₗ[𝕜] W →ₗ[𝕜] 𝕜) (A : U →ₗ[𝕜] V) (g : W → E) (z : U) :
    fourierIntegral e ν (L ∘ₗ A).flip g z = fourierIntegral e ν L.flip g (A z) := by
  simp [fourierIntegral]

/-- If `L (τ x) y = L y x`, the transform for `L` at `z` is the transform for `L.flip` at
`τ z`. -/
theorem fourierIntegral_eq_fourierIntegral_flip (e : AddChar 𝕜 Circle) (μ : Measure V)
    {L : V →ₗ[𝕜] V →ₗ[𝕜] 𝕜} {τ : V → V} (hτ : ∀ x y, L (τ x) y = L y x) (g : V → E) (z : V) :
    fourierIntegral e μ L g z = fourierIntegral e μ L.flip g (τ z) := by
  simp [fourierIntegral, hτ]

end General

variable {V W E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [AddCommGroup W] [Module ℝ W] [NormedAddCommGroup E]
  [NormedSpace ℂ E]

/-- **Changing the pairing.** For a linear automorphism `A` of a finite-dimensional real vector
space and an additive Haar measure, the transform for the pairing `(x, y) ↦ L (A x) y` is
`|det A|⁻¹` times the transform of `f ∘ A⁻¹` for `L`. -/
theorem fourierIntegral_comp_linearEquiv (e : AddChar ℝ Circle) (μ : Measure V)
    [μ.IsAddHaarMeasure] (L : V →ₗ[ℝ] W →ₗ[ℝ] ℝ) (A : V ≃ₗ[ℝ] V) (f : V → E) :
    fourierIntegral e μ (L ∘ₗ (A : V →ₗ[ℝ] V)) f =
      |LinearMap.det (A : V →ₗ[ℝ] V)|⁻¹ • fourierIntegral e μ L (f ∘ A.symm) := by
  ext w
  have h := Measure.integral_comp_linearMap μ (fun x ↦ e (-L x w) • f (A.symm x))
    (A : V →ₗ[ℝ] V)
  simpa [fourierIntegral] using h

end VectorFourier
