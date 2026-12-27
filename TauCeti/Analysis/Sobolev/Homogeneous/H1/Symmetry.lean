/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Complexification.Conj
public import TauCeti.Analysis.Sobolev.D1p0.Dilation
public import TauCeti.Analysis.Sobolev.D1p0.Translation
public import TauCeti.Analysis.Sobolev.Homogeneous.H1.Basic
public import TauCeti.MeasureTheory.Function.Lp.Dilation
public import TauCeti.MeasureTheory.Function.Lp.Star
import TauCeti.MeasureTheory.Measure.Restrict

/-!
# The symmetries of `\dot H^1(E)`

The energy-critical Schrödinger and wave equations on a Euclidean space `E` of dimension
`n ≥ 3` are invariant under translations, under the `\dot H^1`-critical dilations
`f ↦ λ^{-(n - 2)/2} f(·/λ)`, under phases `f ↦ e^{iθ} f`, and under complex conjugation. This file
makes the first, second and fourth of these act on the complex homogeneous space
`\dot H^1(E)` of `TauCeti.Analysis.Sobolev.Homogeneous.H1.Basic`, and shows that each preserves both
norms the equations see: the energy norm `‖∇f‖₂` and, through the Sobolev embedding
`TauCeti.HomogeneousH1.sobolevEmbeddingL`, the critical norm `‖f‖_{2*}`, `2* = 2n/(n - 2)`. Phases
are scalar multiplication by a complex number of modulus one: they preserve `‖∇f‖₂` by
`norm_smul` and commute with the Sobolev embedding by `map_smul`, so they need nothing new.

Since `\dot H^1(E)` is the `L²` complexification of the real space `D^{1,2}_0(E)`, translations
and dilations are the complexifications (`LinearIsometryEquiv.complexifyL2`) of the real
translations `TauCeti.D1p0.translate` and dilations `TauCeti.D1p0.dilate`; they are complex-linear
isometric equivalences, so unitary. Conjugation `u + i v ↦ u - i v` is the antiunitary involution
`TauCeti.complexificationConjₗᵢ` of the complexification.

The translation `TauCeti.HomogeneousH1.translate h` sends `f` to `f(· + h)`, following
`TauCeti.D1p0.translate` and `MeasureTheory.Measure.translateLp`; the translation
`T_{x₀} f = f(· - x₀)` of Kenig and Merle is `translate (-x₀)`. The dilation
`TauCeti.HomogeneousH1.dilate E r hr` by `r > 0` is `D_r f = r^{-(n - 2)/2} f(r⁻¹ ·)`. On the
Sobolev side they are the translation `MeasureTheory.Measure.translateLp` and the normalized
dilation `MeasureTheory.Measure.dilateLp` of `L^{2*}(E; ℂ)`, both isometric; the normalization
`r^{-n/2*}` of the latter is `r^{-(n - 2)/2}` exactly because `2*` is the Sobolev exponent of
`\dot H^1`. Conjugation is the pointwise `star` of `L^{2*}(E; ℂ)`, which is isometric
(`MeasureTheory.Lp.instNormedStarGroup`).

## Main declarations

* `TauCeti.HomogeneousH1.translate`: translation `f ↦ f(· + h)`, a unitary operator of
  `\dot H^1(E)`, with the action laws `translate_zero`, `translate_add`, `translate_symm`, strong
  continuity `continuous_translate`, the gradient `gradient_translate` and the Sobolev side
  `sobolevEmbeddingL_translate`.
* `TauCeti.HomogeneousH1.dilate`: the critical dilation `f ↦ r^{-(n - 2)/2} f(r⁻¹ ·)`, a unitary
  operator of `\dot H^1(E)`, with the action laws `dilate_one`, `dilate_mul`, `dilate_symm`, the
  gradient `gradient_dilate` and the Sobolev side `sobolevEmbeddingL_dilate`.
* `TauCeti.HomogeneousH1.translate_dilate`: translating a dilate is dilating a translate,
  `T_h D_r = D_r T_{h/r}`.
* `TauCeti.HomogeneousH1.gradient_complexificationConj` and
  `TauCeti.HomogeneousH1.sobolevEmbeddingL_complexificationConj`: conjugation conjugates the
  gradient and the function.

## References

* C. E. Kenig and F. Merle, *Global well-posedness, scattering and blow-up for the
  energy-critical, focusing, non-linear Schrödinger equation in the radial case*, Invent. Math.
  166 (2006), 645–675, Section 2, for the symmetries of `\dot H^1(ℝ^n)`.
* E. H. Lieb and M. Loss, *Analysis*, 2nd ed., Graduate Studies in Mathematics 14, AMS (2001),
  Sections 8.2–8.3, for the invariance of Sobolev's inequality under them.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Module TopologicalSpace WithLp
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

namespace HomogeneousH1

/-! ### Translations -/

/-- **Translation on `\dot H^1(E)`** by `h`, `f ↦ f(· + h)`, as a unitary operator: the
complexification of the real translation `TauCeti.D1p0.translate` of the real and imaginary parts.
It translates the gradient (`TauCeti.HomogeneousH1.gradient_translate`) and, through the Sobolev
embedding, the function (`TauCeti.HomogeneousH1.sobolevEmbeddingL_translate`). Its inverse is
translation by `-h`. -/
def translate (h : E) : HomogeneousH1 E ≃ₗᵢ[ℂ] HomogeneousH1 E :=
  (D1p0.translate volume 2 h).complexifyL2

/-- The real part of a translate is the translate of the real part. -/
@[simp]
theorem ofLp_translate_re (h : E) (f : HomogeneousH1 E) :
    (translate h f).ofLp.re = D1p0.translate volume 2 h f.ofLp.re := by
  simp [translate]

/-- The imaginary part of a translate is the translate of the imaginary part. -/
@[simp]
theorem ofLp_translate_im (h : E) (f : HomogeneousH1 E) :
    (translate h f).ofLp.im = D1p0.translate volume 2 h f.ofLp.im := by
  simp [translate]

/-- Translation by zero is the identity. -/
@[simp]
theorem translate_zero (f : HomogeneousH1 E) : translate 0 f = f := by
  apply ofLp_injective 2
  refine Complexification.ext ?_ ?_ <;> simp

/-- The translations form an additive action. -/
theorem translate_add (h k : E) (f : HomogeneousH1 E) :
    translate (h + k) f = translate h (translate k f) := by
  apply ofLp_injective 2
  refine Complexification.ext ?_ ?_ <;> simp only [ofLp_translate_re, ofLp_translate_im] <;>
    exact D1p0.translate_add h k _

/-- The inverse of a translation is translation by the opposite vector. -/
@[simp]
theorem translate_symm (h : E) : (translate h).symm = translate (-h) := by
  ext1 f
  apply (translate h).injective
  rw [LinearIsometryEquiv.apply_symm_apply, ← translate_add, add_neg_cancel, translate_zero]

/-- **Translations are strongly continuous**: the translate of a fixed `f ∈ \dot H^1(E)` depends
continuously on the translation vector. -/
theorem continuous_translate (f : HomogeneousH1 E) : Continuous fun h : E ↦ translate h f := by
  have hpair : Continuous fun h : E ↦ (toLp 2 (D1p0.translate volume 2 h f.ofLp.re,
      D1p0.translate volume 2 h f.ofLp.im) : WithLp 2 (D1p0 (volume : Measure E) ⊤ 2 ×
        D1p0 (volume : Measure E) ⊤ 2)) :=
    (prod_continuous_toLp _ _ _).comp
      ((D1p0.continuous_translate (by simp) f.ofLp.re).prodMk
        (D1p0.continuous_translate (by simp) f.ofLp.im))
  refine ((complexificationEquivProd _).symm.continuous.comp hpair).congr fun h ↦ ?_
  apply ofLp_injective 2
  refine Complexification.ext ?_ ?_ <;> simp

/-- **The gradient of a translate** is the translated gradient: `∇(f(· + h)) = (∇f)(· + h)` almost
everywhere. -/
theorem gradient_translate (h : E) (f : HomogeneousH1 E) :
    gradient (translate h f) =ᵐ[volume] fun x ↦ gradient f (x + h) := by
  filter_upwards [Measure.ae_le_ae_restrict_coe_opens_top
      (Measure.coeFn_translateLp (mu := volume.restrict ((⊤ : Opens E) : Set E)) (p := 2) h
        (f.ofLp.re : Lp E 2 (volume.restrict ((⊤ : Opens E) : Set E)))),
    Measure.ae_le_ae_restrict_coe_opens_top
      (Measure.coeFn_translateLp (mu := volume.restrict ((⊤ : Opens E) : Set E)) (p := 2) h
        (f.ofLp.im : Lp E 2 (volume.restrict ((⊤ : Opens E) : Set E))))] with x hre him
  apply ofLp_injective 2
  ext
  · rw [ofLp_gradient_re, ofLp_translate_re, D1p0.coe_translate, hre, ofLp_gradient_re,
      Function.comp_apply]
  · rw [ofLp_gradient_im, ofLp_translate_im, D1p0.coe_translate, him, ofLp_gradient_im,
      Function.comp_apply]

variable {q : ℝ≥0∞}

/-- **The Sobolev embedding intertwines the translations**: the function represented by the
translate of `f` is the translate `x ↦ f(x + h)` in `L^q(E; ℂ)` of the function `f` represents. In
particular translations preserve the critical norm `‖f‖_q`, `q = 2d/(d - 2)`. -/
theorem sobolevEmbeddingL_translate (hq : q ≠ ∞) (hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹)
    (h : E) (f : HomogeneousH1 E) :
    letI := Fact.mk (one_le_of_inv_add_eq_inv hexp)
    sobolevEmbeddingL hexp (translate h f) =
      (volume : Measure E).translateLp q h (sobolevEmbeddingL hexp f) := by
  let _ := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  refine Lp.ext ?_
  filter_upwards [coeFn_sobolevEmbeddingL hexp (translate h f),
    Measure.coeFn_translateLp (mu := (volume : Measure E)) h (sobolevEmbeddingL hexp f),
    (measurePreserving_add_right (volume : Measure E) h).quasiMeasurePreserving.ae_eq_comp
      (coeFn_sobolevEmbeddingL hexp f),
    Measure.ae_le_ae_restrict_coe_opens_top
      (Measure.coeFn_translateLp (mu := volume.restrict ((⊤ : Opens E) : Set E)) h
        (D1p0.sobolevEmbeddingL hexp f.ofLp.re)),
    Measure.ae_le_ae_restrict_coe_opens_top
      (Measure.coeFn_translateLp (mu := volume.restrict ((⊤ : Opens E) : Set E)) h
        (D1p0.sobolevEmbeddingL hexp f.ofLp.im))] with x h₁ h₂ h₃ hre him
  simp only [Function.comp_apply] at h₂ h₃ hre him
  rw [h₁, h₂, h₃, ofLp_translate_re, ofLp_translate_im, D1p0.sobolevEmbeddingL_translate hq,
    D1p0.sobolevEmbeddingL_translate hq, hre, him]

/-! ### Dilations -/

variable (E) in
/-- **The critical dilation on `\dot H^1(E)`** by `r > 0`,
`f ↦ r ^ (-(n - 2) / 2) • f (r⁻¹ • ·)` with `n = dim E`, as a unitary operator: the
complexification of the real dilation `TauCeti.D1p0.dilate` of the real and imaginary parts. It
sends the gradient to `r ^ (-n / 2) • (∇f) (r⁻¹ • ·)` (`TauCeti.HomogeneousH1.gradient_dilate`)
and, through the Sobolev embedding, acts on the function by the normalized dilation of
`L^{2*}(E; ℂ)` (`TauCeti.HomogeneousH1.sobolevEmbeddingL_dilate`). Its inverse is the dilation by
`r⁻¹`. -/
def dilate (r : ℝ) (hr : 0 < r) : HomogeneousH1 E ≃ₗᵢ[ℂ] HomogeneousH1 E :=
  (D1p0.dilate volume 2 r hr).complexifyL2

variable {r s : ℝ}

/-- The real part of a dilate is the dilate of the real part. -/
@[simp]
theorem ofLp_dilate_re (hr : 0 < r) (f : HomogeneousH1 E) :
    (dilate E r hr f).ofLp.re = D1p0.dilate volume 2 r hr f.ofLp.re := by
  simp [dilate]

/-- The imaginary part of a dilate is the dilate of the imaginary part. -/
@[simp]
theorem ofLp_dilate_im (hr : 0 < r) (f : HomogeneousH1 E) :
    (dilate E r hr f).ofLp.im = D1p0.dilate volume 2 r hr f.ofLp.im := by
  simp [dilate]

/-- Dilation by `1` is the identity. -/
@[simp]
theorem dilate_one (f : HomogeneousH1 E) : dilate E 1 one_pos f = f := by
  apply ofLp_injective 2
  refine Complexification.ext ?_ ?_ <;> simp

/-- Dilating by `r * s` is dilating by `s` and then by `r`. -/
theorem dilate_mul (hr : 0 < r) (hs : 0 < s) (f : HomogeneousH1 E) :
    dilate E (r * s) (mul_pos hr hs) f = dilate E r hr (dilate E s hs f) := by
  apply ofLp_injective 2
  refine Complexification.ext ?_ ?_ <;> simp only [ofLp_dilate_re, ofLp_dilate_im] <;>
    exact D1p0.dilate_mul hr hs _

/-- The inverse of a dilation is the dilation by the inverse factor. -/
@[simp]
theorem dilate_symm (hr : 0 < r) : (dilate E r hr).symm = dilate E r⁻¹ (inv_pos.2 hr) := by
  rw [dilate, dilate, LinearIsometryEquiv.complexifyL2_symm, D1p0.dilate_symm]

/-- **The gradient of a dilate**: almost everywhere,
`∇(r ^ (-(n - 2) / 2) • f (r⁻¹ • ·)) = r ^ (-n / 2) • (∇f) (r⁻¹ • ·)`, where `n = dim E`. -/
theorem gradient_dilate (hr : 0 < r) (f : HomogeneousH1 E) :
    gradient (dilate E r hr f) =ᵐ[volume] fun x ↦
      r ^ (-((finrank ℝ E : ℝ) / 2)) • gradient f (r⁻¹ • x) := by
  filter_upwards [Measure.ae_le_ae_restrict_coe_opens_top
      (Measure.coeFn_dilateLp (μ := volume.restrict ((⊤ : Opens E) : Set E)) (𝕜 := ℝ) (p := 2)
        hr (f.ofLp.re : Lp E 2 (volume.restrict ((⊤ : Opens E) : Set E)))),
    Measure.ae_le_ae_restrict_coe_opens_top
      (Measure.coeFn_dilateLp (μ := volume.restrict ((⊤ : Opens E) : Set E)) (𝕜 := ℝ) (p := 2)
        hr (f.ofLp.im : Lp E 2 (volume.restrict ((⊤ : Opens E) : Set E))))] with x hre him
  apply ofLp_injective 2
  ext
  · rw [ofLp_gradient_re, ofLp_dilate_re, D1p0.coe_dilate, hre]
    simp
  · rw [ofLp_gradient_im, ofLp_dilate_im, D1p0.coe_dilate, him]
    simp

/-- **The Sobolev embedding intertwines the dilations**: the function represented by the dilate of
`f` by `r` is the normalized dilate `r ^ (-n / q) • F (r⁻¹ • ·)` in `L^q(E; ℂ)` of the function `F`
that `f` represents, since `-n / q = -(n - 2) / 2`. In particular dilations preserve the critical
norm `‖f‖_q`, `q = 2n/(n - 2)`. -/
theorem sobolevEmbeddingL_dilate (hq : q ≠ ∞) (hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹)
    (hr : 0 < r) (f : HomogeneousH1 E) :
    letI := Fact.mk (one_le_of_inv_add_eq_inv hexp)
    sobolevEmbeddingL hexp (dilate E r hr f) =
      (volume : Measure E).dilateLp ℂ q r hr (sobolevEmbeddingL hexp f) := by
  let _ := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  refine Lp.ext ?_
  filter_upwards [coeFn_sobolevEmbeddingL hexp (dilate E r hr f),
    Measure.coeFn_dilateLp (μ := (volume : Measure E)) (𝕜 := ℂ) hr (sobolevEmbeddingL hexp f),
    (Measure.quasiMeasurePreserving_smul (volume : Measure E) (inv_ne_zero hr.ne')).ae_eq_comp
      (coeFn_sobolevEmbeddingL hexp f),
    Measure.ae_le_ae_restrict_coe_opens_top
      (Measure.coeFn_dilateLp (μ := volume.restrict ((⊤ : Opens E) : Set E)) (𝕜 := ℝ) hr
        (D1p0.sobolevEmbeddingL hexp f.ofLp.re)),
    Measure.ae_le_ae_restrict_coe_opens_top
      (Measure.coeFn_dilateLp (μ := volume.restrict ((⊤ : Opens E) : Set E)) (𝕜 := ℝ) hr
        (D1p0.sobolevEmbeddingL hexp f.ofLp.im))] with x h₁ h₂ h₃ hre him
  simp only [Function.comp_apply] at h₃
  rw [h₁, h₂, h₃, ofLp_dilate_re, ofLp_dilate_im, D1p0.sobolevEmbeddingL_dilate hq,
    D1p0.sobolevEmbeddingL_dilate hq, hre, him]
  simp only [Complex.real_smul, smul_eq_mul, Complex.ofReal_mul]
  ring

/-- **Translating a dilate is dilating a translate**: `T_h D_r = D_r T_{r⁻¹ h}`, since
`f (r⁻¹ • (x + h)) = f (r⁻¹ • x + r⁻¹ • h)`. -/
theorem translate_dilate (hr : 0 < r) (h : E) (f : HomogeneousH1 E) :
    translate h (dilate E r hr f) = dilate E r hr (translate (r⁻¹ • h) f) := by
  apply ofLp_injective 2
  refine Complexification.ext ?_ ?_ <;> apply Subtype.ext <;>
    simp only [ofLp_translate_re, ofLp_translate_im, ofLp_dilate_re, ofLp_dilate_im,
      D1p0.coe_translate, D1p0.coe_dilate, Measure.translateLp_dilateLp hr]

/-! ### Conjugation -/

/-- **The gradient of the conjugate** is the conjugate gradient: `∇ conj f = conj ∇f` almost
everywhere. -/
theorem gradient_complexificationConj (f : HomogeneousH1 E) :
    gradient (complexificationConj _ f) =ᵐ[volume] fun x ↦
      complexificationConj E (gradient f x) := by
  filter_upwards [Measure.ae_le_ae_restrict_coe_opens_top
    (Lp.coeFn_neg (f.ofLp.im : Lp E 2 (volume.restrict ((⊤ : Opens E) : Set E))))] with x hx
  apply ofLp_injective 2
  refine Complexification.ext ?_ ?_
  · simp [complexificationConj_apply]
  · rw [ofLp_gradient_im, complexificationConj_apply, ofLp_toLp, Complexification.conj_im,
      Submodule.coe_neg, hx, Pi.neg_apply, complexificationConj_apply, ofLp_toLp,
      Complexification.conj_im, ofLp_gradient_im]

/-- **The Sobolev embedding intertwines conjugation**: the function represented by the conjugate
of `f` is the complex conjugate of the function `f` represents. In particular conjugation preserves
the critical norm `‖f‖_q`, `q = 2d/(d - 2)`. -/
theorem sobolevEmbeddingL_complexificationConj (hexp : q⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹)
    (f : HomogeneousH1 E) :
    sobolevEmbeddingL hexp (complexificationConj _ f) = star (sobolevEmbeddingL hexp f) := by
  let _ := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  refine Lp.ext ?_
  filter_upwards [coeFn_sobolevEmbeddingL hexp (complexificationConj _ f),
    Lp.coeFn_star (sobolevEmbeddingL hexp f), coeFn_sobolevEmbeddingL hexp f,
    Measure.ae_le_ae_restrict_coe_opens_top
      (Lp.coeFn_neg (D1p0.sobolevEmbeddingL hexp f.ofLp.im))] with x h₁ h₂ h₃ him
  have hre : (complexificationConj _ f).ofLp.re = f.ofLp.re := by
    simp [complexificationConj_apply]
  have hconj : (complexificationConj _ f).ofLp.im = -f.ofLp.im := by
    simp [complexificationConj_apply]
  rw [h₁, h₂, Pi.star_apply, h₃, hre, hconj, map_neg, him, Pi.neg_apply]
  apply Complex.ext <;> simp

end HomogeneousH1

end TauCeti
