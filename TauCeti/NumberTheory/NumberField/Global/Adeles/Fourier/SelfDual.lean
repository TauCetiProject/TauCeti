/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.Dilation
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.SchwartzBruhat.Basic
public import TauCeti.NumberTheory.NumberField.Global.Adeles.SelfDualHaar
import TauCeti.Analysis.Fourier.Dilation
import TauCeti.NumberTheory.NumberField.Discriminant.Basic

/-!
# Fourier inversion for the self-dual measure on the adeles

Let `K` be a number field with discriminant `d_K` and adeles `𝔸_K`, with standard character `ψ`.
The adelic Fourier transform `adeleFourier` of
`TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.SchwartzBruhat.Basic` is taken for the
normalized Haar measure `adeleHaar` and satisfies `𝓕 (𝓕 f) (x) = |d_K| • f (-x)` on the adelic
Schwartz–Bruhat space `S(𝔸_K)`. This file takes the transform

`𝓕_sd f (y) = ∫ ψ (-x y) f (x) dx`

for the self-dual measure `dx = adeleSelfDualHaar K = |d_K|^(-1/2) adeleHaar`
(`adeleSelfDualFourier`) and shows that it is the normalization for which Fourier inversion holds
with constant one: `𝓕_sd (𝓕_sd f) (x) = f (-x)` for `f ∈ S(𝔸_K)`.

More generally, an additive Haar measure `μ` on `𝔸_K` is `c • adeleSelfDualHaar K` with
`c = μ(𝔸_K / K)` the covolume of `K`
(`eq_measure_adeleFundamentalDomain_smul_adeleSelfDualHaar`), and the transform for `μ` then
satisfies `𝓕_μ (𝓕_μ f) (x) = c² • f (-x)`. So `adeleSelfDualHaar K` is the only Haar measure for
which the double transform of some nonzero Schwartz–Bruhat function is `f (-x)`.

These statements hold for every shifted character `ψ_a = ψ (a ·)` with `a` an idele: the transform
for `ψ_a` is the transform for `ψ` read at `a y` (`VectorFourier.fourierIntegral_mulShift`), and the
dilation formula `adeleSelfDualFourier_comp_mul` gives `𝓕_{ψ_a, μ} (𝓕_{ψ_a, μ} f) (x) =
c² ‖a‖⁻¹ • f (-x)`. So the self-dual measure of `ψ_a` is `‖a‖^(1/2) • adeleSelfDualHaar K`; the
statements for `ψ` are the case `a = 1`. The case `a ∈ K^×` and the characters trivial on `K` are
in `TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.ChangeOfCharacter`.

## Main definitions

* `TauCeti.GlobalNumberFields.adeleSelfDualFourier`: the adelic Fourier transform for the
  self-dual measure.
* `TauCeti.GlobalNumberFields.adeleSchwartzBruhatSelfDualFourier`: the self-dual transform as a
  `ℂ`-linear automorphism of `S(𝔸_K)`.

## Main results

* `TauCeti.GlobalNumberFields.adeleSelfDualFourier_eq_smul`: `𝓕_sd = |d_K|^(-1/2) • 𝓕`.
* `TauCeti.GlobalNumberFields.adeleSelfDualFourier_adeleTensor`: the self-dual transform acts
  factorwise.
* `TauCeti.GlobalNumberFields.adeleSelfDualFourier_mem_adeleSchwartzBruhat`: it preserves
  `S(𝔸_K)`.
* `TauCeti.GlobalNumberFields.adeleSelfDualFourier_adeleSelfDualFourier`: Fourier inversion
  `𝓕_sd (𝓕_sd f) (x) = f (-x)` on `S(𝔸_K)`.
* `TauCeti.GlobalNumberFields.integral_finiteAdeleSelfDualHaar_eq_mul_finiteAdeleFourier`,
  `TauCeti.GlobalNumberFields.mul_finiteAdeleFourier_mul_finiteAdeleFourier`: the finite part of
  the self-dual transform is `|d_K|^(-1/2) 𝓕_f`, and it satisfies Fourier inversion on test
  functions of `𝔸_f`.
* `TauCeti.GlobalNumberFields.adeleSelfDualFourier_comp_mul`: for an idele `a`,
  `𝓕_sd (f (a ·)) (y) = ‖a‖⁻¹ • 𝓕_sd f (a⁻¹ y)`.
* `TauCeti.GlobalNumberFields.adeleSchwartzBruhatSelfDualFourier_apply_apply`,
  `TauCeti.GlobalNumberFields.adeleSchwartzBruhatSelfDualFourier_symm_apply`: its square is
  `f ↦ f (-·)` and its inverse is `f ↦ 𝓕_sd f (-·)`.
* `TauCeti.GlobalNumberFields.adeleSchwartzBruhatSelfDualFourier_pow_four`: the self-dual
  transform has order dividing four on `S(𝔸_K)`.
* `TauCeti.GlobalNumberFields.fourierIntegral_mulShift_smul_adeleSelfDualHaar`: the transform
  for `ψ (a ·)` and `c • adeleSelfDualHaar K` is `c • 𝓕_sd f (a ·)`;
  `TauCeti.GlobalNumberFields.fourierIntegral_mulShift_mem_adeleSchwartzBruhat`: for an idele `a`
  it preserves `S(𝔸_K)`.
* `TauCeti.GlobalNumberFields.fourierIntegral_fourierIntegral_mulShift_adeleAddChar`: for an idele
  `a` and an additive Haar measure `μ`, the double transform for `ψ (a ·)` is
  `μ(𝔸_K / K)² ‖a‖⁻¹ • f (-x)`;
  `TauCeti.GlobalNumberFields.fourierIntegral_fourierIntegral_adeleAddChar` is the case `a = 1`.
* `TauCeti.GlobalNumberFields.fourierIntegral_fourierIntegral_mulShift_sqrt_ideleNorm_smul` and
  (in the same namespace)
  `eq_sqrt_ideleNorm_smul_adeleSelfDualHaar_of_fourierIntegral_fourierIntegral`,
  `eq_sqrt_ideleNorm_smul_adeleSelfDualHaar_iff_fourierIntegral_fourierIntegral`: the self-dual
  measure of `ψ (a ·)` is `‖a‖^(1/2) • adeleSelfDualHaar K`.
* `TauCeti.GlobalNumberFields.eq_adeleSelfDualHaar_of_fourierIntegral_fourierIntegral`,
  `TauCeti.GlobalNumberFields.eq_adeleSelfDualHaar_iff_fourierIntegral_fourierIntegral`: the
  self-dual measure is the only additive Haar measure on `𝔸_K` for which Fourier inversion holds
  with constant one on `S(𝔸_K)`.

## References

Riemann–Masullo (https://github.com/mccorvie/riemann-masullo) proves Fourier inversion for the
adelic Tamagawa measure on Bruhat's intrinsic Schwartz–Bruhat space (`adeleSchwartzFourier` in
`RiemannMasullo/Ch02_AdelicTheta/Sec2a.lean`, through `additiveTamagawaMeasure_selfDual` in
`RiemannMasullo/AppA_AlgebraicNT/Sec3.lean`); here the statement is deduced from the inversion
formula for `adeleHaar` and the comparison `adeleSelfDualHaar_eq_smul`.

* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, in J. W. S. Cassels
  and A. Fröhlich, eds., *Algebraic Number Theory* (1967), §4.1, Theorem 4.1.4.
* A. Weil, *Basic Number Theory*, Chapter VII, §2.
-/

public section
noncomputable section

open IsDedekindDomain MeasureTheory Measure NumberField NumberField.mixedEmbedding SchwartzMap
open scoped NumberField.AdeleRing NNReal ENNReal

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]

local notation "𝔸f" => FiniteAdeleRing (𝓞 K) K

/-! ### The self-dual transform -/

variable (K) in
/-- **The adelic Fourier transform for the self-dual measure**:
`𝓕_sd f (y) = ∫ ψ (-x y) f (x) dx`, where `ψ` is the standard character of `𝔸_K` and `dx` is the
self-dual measure `adeleSelfDualHaar K`. It is `|d_K|^(-1/2)` times the transform `adeleFourier`
for the normalized measure (`adeleSelfDualFourier_eq_smul`). -/
def adeleSelfDualFourier (f : 𝔸[K] → ℂ) : 𝔸[K] → ℂ :=
  VectorFourier.fourierIntegral (adeleAddChar K) (adeleSelfDualHaar K) (LinearMap.mul 𝔸[K] 𝔸[K]) f

theorem adeleSelfDualFourier_eq_fourierIntegral (f : 𝔸[K] → ℂ) :
    adeleSelfDualFourier K f =
      VectorFourier.fourierIntegral (adeleAddChar K) (adeleSelfDualHaar K)
        (LinearMap.mul 𝔸[K] 𝔸[K]) f :=
  (rfl)

theorem adeleSelfDualFourier_apply (f : 𝔸[K] → ℂ) (y : 𝔸[K]) :
    adeleSelfDualFourier K f y = ∫ x, adeleAddChar K (-(x * y)) • f x ∂adeleSelfDualHaar K :=
  (rfl)

/-- **The self-dual transform is `|d_K|^(-1/2)` times the transform for `adeleHaar`.** -/
theorem adeleSelfDualFourier_eq_smul (f : 𝔸[K] → ℂ) :
    adeleSelfDualFourier K f = (√|(discr K : ℝ)|)⁻¹ • adeleFourier K f := by
  have h : (((NNReal.sqrt ‖discr K‖₊)⁻¹ : ℝ≥0) : ℝ) = (√|(discr K : ℝ)|)⁻¹ := by
    rw [NNReal.coe_inv, Real.coe_sqrt, coe_nnNorm, Int.norm_eq_abs]
  rw [adeleSelfDualFourier_eq_fourierIntegral, adeleFourier_eq_fourierIntegral,
    adeleSelfDualHaar_eq_smul,
    VectorFourier.fourierIntegral_smul_nnreal_measure, h]

/-- Pointwise form of `adeleSelfDualFourier_eq_smul`. -/
theorem adeleSelfDualFourier_apply_eq_smul (f : 𝔸[K] → ℂ) (y : 𝔸[K]) :
    adeleSelfDualFourier K f y = (√|(discr K : ℝ)|)⁻¹ • adeleFourier K f y := by
  rw [adeleSelfDualFourier_eq_smul, Pi.smul_apply]

/-- The self-dual transform is additive on functions integrable for the self-dual measure. -/
theorem adeleSelfDualFourier_add {f g : 𝔸[K] → ℂ} (hf : Integrable f (adeleSelfDualHaar K))
    (hg : Integrable g (adeleSelfDualHaar K)) :
    adeleSelfDualFourier K (f + g) = adeleSelfDualFourier K f + adeleSelfDualFourier K g :=
  VectorFourier.fourierIntegral_add continuous_adeleAddChar continuous_mul hf hg

/-- The self-dual transform is `ℂ`-homogeneous. -/
theorem adeleSelfDualFourier_smul (c : ℂ) (f : 𝔸[K] → ℂ) :
    adeleSelfDualFourier K (c • f) = c • adeleSelfDualFourier K f :=
  VectorFourier.fourierIntegral_const_smul _ _ _ _ c

/-- The self-dual transform of zero is zero. -/
@[simp]
theorem adeleSelfDualFourier_zero : adeleSelfDualFourier K 0 = 0 := by
  simpa using adeleSelfDualFourier_smul (K := K) 0 0

open scoped Classical in
/-- **The self-dual transform acts factorwise**: the transform of `φ ⊗ g` is
`mixedSchwartzFourier K φ ⊗ |d_K|^(-1/2) 𝓕_f g`. -/
theorem adeleSelfDualFourier_adeleTensor (φ : 𝓢(mixedSpace K, ℂ)) (g : 𝔸f → ℂ) :
    adeleSelfDualFourier K (adeleTensor K φ g) =
      adeleTensor K (mixedSchwartzFourier K φ) ((√|(discr K : ℝ)|)⁻¹ • finiteAdeleFourier K g) := by
  ext y
  rw [adeleSelfDualFourier_apply_eq_smul, adeleFourier_adeleTensor, adeleTensor_apply,
    adeleTensor_apply, Pi.smul_apply, Complex.real_smul, Complex.real_smul]
  ring

/-- **The self-dual transform preserves `S(𝔸_K)`.** -/
theorem adeleSelfDualFourier_mem_adeleSchwartzBruhat {f : 𝔸[K] → ℂ}
    (hf : f ∈ adeleSchwartzBruhat K) : adeleSelfDualFourier K f ∈ adeleSchwartzBruhat K := by
  rw [adeleSelfDualFourier_eq_smul, ← Complex.coe_smul]
  exact Submodule.smul_mem _ _ (adeleFourier_mem_adeleSchwartzBruhat hf)

/-- **Fourier inversion for the self-dual measure.** For an adelic Schwartz–Bruhat function `f`,
`𝓕_sd (𝓕_sd f) (x) = f (-x)`: the self-dual measure is the normalization for which inversion holds
with constant one. -/
@[simp]
theorem adeleSelfDualFourier_adeleSelfDualFourier {f : 𝔸[K] → ℂ}
    (hf : f ∈ adeleSchwartzBruhat K) (x : 𝔸[K]) :
    adeleSelfDualFourier K (adeleSelfDualFourier K f) x = f (-x) := by
  have hs := (sqrt_abs_cast_discr_pos K).ne'
  have hsq : (√|(discr K : ℝ)|)⁻¹ * (√|(discr K : ℝ)|)⁻¹ * |(discr K : ℝ)| = 1 := by
    rw [← mul_inv, Real.mul_self_sqrt (abs_nonneg _), inv_mul_cancel₀ (by simpa using hs)]
  rw [adeleSelfDualFourier_apply_eq_smul, adeleSelfDualFourier_eq_smul,
    ← Complex.coe_smul _ (adeleFourier K f), adeleFourier_smul, Pi.smul_apply,
    adeleFourier_adeleFourier hf, Complex.coe_smul, smul_smul, smul_smul, hsq, one_smul]

/-- **The self-dual transform of a dilation by an idele**:
`𝓕_sd (f (a ·)) (y) = ‖a‖⁻¹ • 𝓕_sd f (a⁻¹ y)`, where `‖a‖` is the idele norm. No integrability
hypothesis is needed. -/
theorem adeleSelfDualFourier_comp_mul (a : IdeleGroup (𝓞 K) K) (f : 𝔸[K] → ℂ) (y : 𝔸[K]) :
    adeleSelfDualFourier K (fun x ↦ f ((a : 𝔸[K]) * x)) y =
      ((ideleNorm a : ℝ≥0) : ℝ)⁻¹ • adeleSelfDualFourier K f ((↑a⁻¹ : 𝔸[K]) * y) := by
  rw [adeleSelfDualFourier_apply_eq_smul, adeleFourier_comp_mul,
    adeleSelfDualFourier_apply_eq_smul, smul_comm]

/-! ### The finite part of the self-dual transform -/

/-- **The finite part of the self-dual transform**: the transform of `g` on `𝔸_f` for the standard
character and the finite self-dual measure `finiteAdeleSelfDualHaar K` is `|d_K|^(-1/2)` times
`finiteAdeleFourier K g`. -/
theorem integral_finiteAdeleSelfDualHaar_eq_mul_finiteAdeleFourier (g : 𝔸f → ℂ) (y : 𝔸f) :
    ∫ x, finiteAdeleAddChar K (-(x * y)) • g x ∂finiteAdeleSelfDualHaar K =
      (((√|(discr K : ℝ)|)⁻¹ : ℝ) : ℂ) * finiteAdeleFourier K g y := by
  have h : (((NNReal.sqrt ‖discr K‖₊)⁻¹ : ℝ≥0) : ℝ) = (√|(discr K : ℝ)|)⁻¹ := by
    rw [NNReal.coe_inv, Real.coe_sqrt, coe_nnNorm, Int.norm_eq_abs]
  rw [finiteAdeleSelfDualHaar_eq_smul, integral_smul_nnreal_measure, finiteAdeleFourier_apply,
    NNReal.smul_def, h, Complex.real_smul]

open scoped Classical in
/-- **Fourier inversion for the finite self-dual transform**: the transform
`g ↦ |d_K|^(-1/2) 𝓕_f g` of `integral_finiteAdeleSelfDualHaar_eq_mul_finiteAdeleFourier`
satisfies `𝓕 (𝓕 g) (z) = g (-z)` for a test function `g` on `𝔸_f`. -/
theorem mul_finiteAdeleFourier_mul_finiteAdeleFourier {g : 𝔸f → ℂ} (hg : IsLocallyConstant g)
    (hgc : HasCompactSupport g) (z : 𝔸f) :
    (((√|(discr K : ℝ)|)⁻¹ : ℝ) : ℂ) * finiteAdeleFourier K
      (fun w ↦ (((√|(discr K : ℝ)|)⁻¹ : ℝ) : ℂ) * finiteAdeleFourier K g w) z = g (-z) := by
  have hs : (√|(discr K : ℝ)| : ℂ) ≠ 0 := by exact_mod_cast (sqrt_abs_cast_discr_pos K).ne'
  have hsq : ((|(discr K : ℝ)| : ℝ) : ℂ) = (√|(discr K : ℝ)| : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (abs_nonneg _)]
  have hsmul : (fun w ↦ (((√|(discr K : ℝ)|)⁻¹ : ℝ) : ℂ) * finiteAdeleFourier K g w) =
      (((√|(discr K : ℝ)|)⁻¹ : ℝ) : ℂ) • finiteAdeleFourier K g :=
    funext fun w ↦ by rw [Pi.smul_apply, smul_eq_mul]
  rw [hsmul, finiteAdeleFourier_smul, Pi.smul_apply, finiteAdeleFourier_finiteAdeleFourier hg hgc,
    smul_eq_mul, Complex.real_smul, hsq]
  push_cast
  field_simp

variable (K) in
/-- The self-dual transform on `S(𝔸_K)`, as a `ℂ`-linear endomorphism: `|d_K|^(-1/2)` times
`adeleSchwartzBruhatFourier`. -/
private def adeleSchwartzBruhatSelfDualFourierₗ :
    adeleSchwartzBruhat K →ₗ[ℂ] adeleSchwartzBruhat K :=
  (((√|(discr K : ℝ)|)⁻¹ : ℝ) : ℂ) • adeleSchwartzBruhatFourier K

@[simp]
private theorem coe_adeleSchwartzBruhatSelfDualFourierₗ (f : adeleSchwartzBruhat K) :
    (adeleSchwartzBruhatSelfDualFourierₗ K f : 𝔸[K] → ℂ) = adeleSelfDualFourier K f := by
  rw [adeleSchwartzBruhatSelfDualFourierₗ, LinearMap.smul_apply, Submodule.coe_smul,
    coe_adeleSchwartzBruhatFourier, adeleSelfDualFourier_eq_smul, Complex.coe_smul]

/-- Applying the self-dual transform four times to a Schwartz–Bruhat function gives it back. -/
private theorem adeleSchwartzBruhatSelfDualFourierₗ_four (f : adeleSchwartzBruhat K) :
    adeleSchwartzBruhatSelfDualFourierₗ K (adeleSchwartzBruhatSelfDualFourierₗ K
      (adeleSchwartzBruhatSelfDualFourierₗ K (adeleSchwartzBruhatSelfDualFourierₗ K f))) = f := by
  refine Subtype.ext (funext fun x ↦ ?_)
  have h2 := adeleSelfDualFourier_mem_adeleSchwartzBruhat
    (adeleSelfDualFourier_mem_adeleSchwartzBruhat f.property)
  simp only [coe_adeleSchwartzBruhatSelfDualFourierₗ,
    adeleSelfDualFourier_adeleSelfDualFourier h2, adeleSelfDualFourier_adeleSelfDualFourier
      f.property, neg_neg]

variable (K) in
/-- **The self-dual transform as a linear automorphism of `S(𝔸_K)`.** Its inverse is its cube. -/
def adeleSchwartzBruhatSelfDualFourier : adeleSchwartzBruhat K ≃ₗ[ℂ] adeleSchwartzBruhat K :=
  LinearEquiv.ofLinearMap (adeleSchwartzBruhatSelfDualFourierₗ K)
    (adeleSchwartzBruhatSelfDualFourierₗ K ∘ₗ adeleSchwartzBruhatSelfDualFourierₗ K ∘ₗ
      adeleSchwartzBruhatSelfDualFourierₗ K)
    (LinearMap.ext adeleSchwartzBruhatSelfDualFourierₗ_four)
    (LinearMap.ext adeleSchwartzBruhatSelfDualFourierₗ_four)

@[simp]
theorem coe_adeleSchwartzBruhatSelfDualFourier (f : adeleSchwartzBruhat K) :
    (adeleSchwartzBruhatSelfDualFourier K f : 𝔸[K] → ℂ) = adeleSelfDualFourier K f := by
  rw [adeleSchwartzBruhatSelfDualFourier, LinearEquiv.coe_ofLinearMap,
    coe_adeleSchwartzBruhatSelfDualFourierₗ]

/-- On `S(𝔸_K)` the square of the self-dual transform is `f ↦ (x ↦ f (-x))`. Not `@[simp]`:
`coe_adeleSchwartzBruhatSelfDualFourier` rewrites the left side first, after which
`adeleSelfDualFourier_adeleSelfDualFourier` applies. -/
theorem adeleSchwartzBruhatSelfDualFourier_apply_apply (f : adeleSchwartzBruhat K) (x : 𝔸[K]) :
    (adeleSchwartzBruhatSelfDualFourier K (adeleSchwartzBruhatSelfDualFourier K f) : 𝔸[K] → ℂ) x =
      (f : 𝔸[K] → ℂ) (-x) := by
  simp

/-- The inverse of the self-dual transform on `S(𝔸_K)` is `f ↦ (x ↦ 𝓕_sd f (-x))`. -/
@[simp]
theorem adeleSchwartzBruhatSelfDualFourier_symm_apply (f : adeleSchwartzBruhat K) (x : 𝔸[K]) :
    ((adeleSchwartzBruhatSelfDualFourier K).symm f : 𝔸[K] → ℂ) x =
      adeleSelfDualFourier K f (-x) := by
  simp [adeleSchwartzBruhatSelfDualFourier,
    adeleSelfDualFourier_adeleSelfDualFourier (adeleSelfDualFourier_mem_adeleSchwartzBruhat
      f.property)]

/-- **The self-dual transform has order dividing four on `S(𝔸_K)`.** -/
theorem adeleSchwartzBruhatSelfDualFourier_pow_four :
    adeleSchwartzBruhatSelfDualFourier K ^ 4 = 1 :=
  LinearEquiv.ext fun f ↦ Subtype.ext (funext fun x ↦ by
    have h2 := adeleSelfDualFourier_mem_adeleSchwartzBruhat
      (adeleSelfDualFourier_mem_adeleSchwartzBruhat f.property)
    simp [pow_succ, adeleSelfDualFourier_adeleSelfDualFourier h2])

/-! ### The transform for a shifted character -/

/-- **The Fourier transform for `ψ (a ·)` and a multiple of the self-dual measure**: for every
adele `a` and `c ≥ 0`, the transform for `ψ (a ·)` and `c • adeleSelfDualHaar K` is
`c • 𝓕_sd f (a ·)`. -/
theorem fourierIntegral_mulShift_smul_adeleSelfDualHaar (c : ℝ≥0) (a : 𝔸[K]) (f : 𝔸[K] → ℂ) :
    VectorFourier.fourierIntegral ((adeleAddChar K).mulShift a) (c • adeleSelfDualHaar K)
        (LinearMap.mul 𝔸[K] 𝔸[K]) f =
      ((c : ℝ) : ℂ) • fun y ↦ adeleSelfDualFourier K f (a * y) := by
  ext y
  rw [VectorFourier.fourierIntegral_smul_nnreal_measure, Pi.smul_apply, Pi.smul_apply,
    VectorFourier.fourierIntegral_mulShift, smul_eq_mul, Complex.coe_smul,
    adeleSelfDualFourier_eq_fourierIntegral]

/-- For an idele `a` and any additive Haar measure, the Fourier transform for `ψ (a ·)` preserves
the adelic Schwartz–Bruhat space. -/
theorem fourierIntegral_mulShift_mem_adeleSchwartzBruhat (μ : Measure 𝔸[K]) [μ.IsAddHaarMeasure]
    (a : IdeleGroup (𝓞 K) K) {f : 𝔸[K] → ℂ} (hf : f ∈ adeleSchwartzBruhat K) :
    VectorFourier.fourierIntegral ((adeleAddChar K).mulShift a) μ (LinearMap.mul 𝔸[K] 𝔸[K]) f ∈
      adeleSchwartzBruhat K := by
  rw [eq_measure_adeleFundamentalDomain_smul_adeleSelfDualHaar μ,
    fourierIntegral_mulShift_smul_adeleSelfDualHaar]
  exact Submodule.smul_mem _ _
    (comp_mul_mem_adeleSchwartzBruhat a (adeleSelfDualFourier_mem_adeleSchwartzBruhat hf))

/-! ### Fourier inversion for a shifted character -/

/-- The double transform for `ψ (a ·)` and the measure `c • adeleSelfDualHaar K`, for an idele
`a` and `c ≥ 0`, is `c² ‖a‖⁻¹ • f (-x)`. -/
theorem fourierIntegral_fourierIntegral_mulShift_smul_adeleSelfDualHaar (c : ℝ≥0)
    (a : IdeleGroup (𝓞 K) K) {f : 𝔸[K] → ℂ} (hf : f ∈ adeleSchwartzBruhat K) (x : 𝔸[K]) :
    VectorFourier.fourierIntegral ((adeleAddChar K).mulShift a) (c • adeleSelfDualHaar K)
        (LinearMap.mul 𝔸[K] 𝔸[K])
        (VectorFourier.fourierIntegral ((adeleAddChar K).mulShift a) (c • adeleSelfDualHaar K)
          (LinearMap.mul 𝔸[K] 𝔸[K]) f) x =
      ((c : ℝ) ^ 2 * ((ideleNorm a : ℝ≥0) : ℝ)⁻¹) • f (-x) := by
  have hinv : (↑a⁻¹ : 𝔸[K]) * ((a : 𝔸[K]) * x) = x := by
    rw [← mul_assoc, Units.inv_mul, one_mul]
  rw [fourierIntegral_mulShift_smul_adeleSelfDualHaar,
    fourierIntegral_mulShift_smul_adeleSelfDualHaar, Pi.smul_apply, adeleSelfDualFourier_smul,
    Pi.smul_apply, adeleSelfDualFourier_comp_mul a (adeleSelfDualFourier K f), hinv,
    adeleSelfDualFourier_adeleSelfDualFourier hf]
  simp only [Complex.real_smul, smul_eq_mul]
  push_cast
  ring

/-- **Fourier inversion for a shifted character.** For an idele `a`, an additive Haar measure `μ`
on `𝔸_K` and `f ∈ S(𝔸_K)`, the double transform for the character `ψ (a ·)` and `μ` is
`c² ‖a‖⁻¹ • f (-x)`, where `c = μ(𝔸_K / K)` is the mass of the fundamental domain `F × Ô` of `K`
and `‖a‖` is the idele norm. -/
theorem fourierIntegral_fourierIntegral_mulShift_adeleAddChar (μ : Measure 𝔸[K])
    [μ.IsAddHaarMeasure] (a : IdeleGroup (𝓞 K) K) {f : 𝔸[K] → ℂ}
    (hf : f ∈ adeleSchwartzBruhat K) (x : 𝔸[K]) :
    VectorFourier.fourierIntegral ((adeleAddChar K).mulShift a) μ (LinearMap.mul 𝔸[K] 𝔸[K])
        (VectorFourier.fourierIntegral ((adeleAddChar K).mulShift a) μ
          (LinearMap.mul 𝔸[K] 𝔸[K]) f) x =
      ((μ (adeleFundamentalDomain K)).toReal ^ 2 * ((ideleNorm a : ℝ≥0) : ℝ)⁻¹) • f (-x) := by
  have hμ : μ = (μ (adeleFundamentalDomain K)).toNNReal • adeleSelfDualHaar K :=
    eq_measure_adeleFundamentalDomain_smul_adeleSelfDualHaar μ
  conv_lhs => rw [hμ]
  rw [fourierIntegral_fourierIntegral_mulShift_smul_adeleSelfDualHaar _ a hf,
    ENNReal.coe_toNNReal_eq_toReal]

/-- **Fourier inversion for an arbitrary Haar measure.** For an additive Haar measure `μ` on
`𝔸_K` and `f ∈ S(𝔸_K)`, the double transform for `μ` is `c² • f (-x)`, where `c = μ(𝔸_K / K)` is
the mass of the fundamental domain `F × Ô` of `K`. -/
theorem fourierIntegral_fourierIntegral_adeleAddChar (μ : Measure 𝔸[K])
    [μ.IsAddHaarMeasure] {f : 𝔸[K] → ℂ} (hf : f ∈ adeleSchwartzBruhat K) (x : 𝔸[K]) :
    VectorFourier.fourierIntegral (adeleAddChar K) μ (LinearMap.mul 𝔸[K] 𝔸[K])
        (VectorFourier.fourierIntegral (adeleAddChar K) μ (LinearMap.mul 𝔸[K] 𝔸[K]) f) x =
      (μ (adeleFundamentalDomain K)).toReal ^ 2 • f (-x) := by
  simpa using fourierIntegral_fourierIntegral_mulShift_adeleAddChar μ 1 hf x

/-! ### The self-dual measure of a shifted character -/

/-- **The self-dual measure of `ψ (a ·)`.** For an idele `a`, Fourier inversion
`𝓕 (𝓕 f) (x) = f (-x)` holds on `S(𝔸_K)` for the character `ψ (a ·)` and the measure
`‖a‖^(1/2) • adeleSelfDualHaar K`. -/
theorem fourierIntegral_fourierIntegral_mulShift_sqrt_ideleNorm_smul (a : IdeleGroup (𝓞 K) K)
    {f : 𝔸[K] → ℂ} (hf : f ∈ adeleSchwartzBruhat K) (x : 𝔸[K]) :
    VectorFourier.fourierIntegral ((adeleAddChar K).mulShift a)
        (NNReal.sqrt (ideleNorm a) • adeleSelfDualHaar K) (LinearMap.mul 𝔸[K] 𝔸[K])
        (VectorFourier.fourierIntegral ((adeleAddChar K).mulShift a)
          (NNReal.sqrt (ideleNorm a) • adeleSelfDualHaar K) (LinearMap.mul 𝔸[K] 𝔸[K]) f) x =
      f (-x) := by
  rw [fourierIntegral_fourierIntegral_mulShift_smul_adeleSelfDualHaar _ a hf, ← NNReal.coe_pow,
    NNReal.sq_sqrt, mul_inv_cancel₀ (by simp), one_smul]

/-- **Uniqueness of the self-dual measure of `ψ (a ·)`.** For an idele `a`, if an additive Haar
measure `μ` satisfies Fourier inversion for the character `ψ (a ·)`,
`𝓕_μ (𝓕_μ f) (x) = f (-x)` for all `x`, for one nonzero `f ∈ S(𝔸_K)`, then
`μ = ‖a‖^(1/2) • adeleSelfDualHaar K`. -/
theorem eq_sqrt_ideleNorm_smul_adeleSelfDualHaar_of_fourierIntegral_fourierIntegral
    (μ : Measure 𝔸[K]) [μ.IsAddHaarMeasure] (a : IdeleGroup (𝓞 K) K) {f : 𝔸[K] → ℂ}
    (hf : f ∈ adeleSchwartzBruhat K) (hf0 : f ≠ 0)
    (h : ∀ x, VectorFourier.fourierIntegral ((adeleAddChar K).mulShift a) μ
        (LinearMap.mul 𝔸[K] 𝔸[K]) (VectorFourier.fourierIntegral ((adeleAddChar K).mulShift a) μ
          (LinearMap.mul 𝔸[K] 𝔸[K]) f) x = f (-x)) :
    μ = NNReal.sqrt (ideleNorm a) • adeleSelfDualHaar K := by
  obtain ⟨x, hx⟩ : ∃ x, f (-x) ≠ 0 := by
    by_contra! H
    exact hf0 (funext fun x ↦ by simpa using H (-x))
  set c := (μ (adeleFundamentalDomain K)).toNNReal
  have h1 := h x
  rw [fourierIntegral_fourierIntegral_mulShift_adeleAddChar μ a hf,
    ← ENNReal.coe_toNNReal_eq_toReal] at h1
  have hc : (c : ℝ) ^ 2 * ((ideleNorm a : ℝ≥0) : ℝ)⁻¹ = 1 :=
    (smul_left_injective ℝ hx).eq_iff.mp (h1.trans (one_smul ℝ (f (-x))).symm)
  have hc2 : c ^ 2 = (ideleNorm a : ℝ≥0) := by
    have hn : ((ideleNorm a : ℝ≥0) : ℝ) ≠ 0 := by simp
    exact_mod_cast (mul_inv_eq_one₀ hn).mp hc
  rw [eq_measure_adeleFundamentalDomain_smul_adeleSelfDualHaar μ, ← hc2, NNReal.sqrt_sq]

/-- **Uniqueness of the self-dual measure.** If an additive Haar measure `μ` on `𝔸_K` satisfies
Fourier inversion with constant one, `𝓕_μ (𝓕_μ f) (x) = f (-x)` for all `x`, for one nonzero
`f ∈ S(𝔸_K)`, then `μ` is the self-dual measure. -/
theorem eq_adeleSelfDualHaar_of_fourierIntegral_fourierIntegral (μ : Measure 𝔸[K])
    [μ.IsAddHaarMeasure] {f : 𝔸[K] → ℂ} (hf : f ∈ adeleSchwartzBruhat K) (hf0 : f ≠ 0)
    (h : ∀ x, VectorFourier.fourierIntegral (adeleAddChar K) μ (LinearMap.mul 𝔸[K] 𝔸[K])
        (VectorFourier.fourierIntegral (adeleAddChar K) μ (LinearMap.mul 𝔸[K] 𝔸[K]) f) x =
      f (-x)) :
    μ = adeleSelfDualHaar K := by
  simpa using
    eq_sqrt_ideleNorm_smul_adeleSelfDualHaar_of_fourierIntegral_fourierIntegral μ 1 hf hf0
      (by simpa using h)

/-- **The self-dual measure of `ψ (a ·)` is `‖a‖^(1/2)` times that of `ψ`.** For an idele `a`,
an additive Haar measure `μ` on `𝔸_K` is `‖a‖^(1/2) • adeleSelfDualHaar K` exactly when Fourier
inversion `𝓕_μ (𝓕_μ f) (x) = f (-x)` for the character `ψ (a ·)` holds on `S(𝔸_K)`. -/
theorem eq_sqrt_ideleNorm_smul_adeleSelfDualHaar_iff_fourierIntegral_fourierIntegral
    (μ : Measure 𝔸[K]) [μ.IsAddHaarMeasure] (a : IdeleGroup (𝓞 K) K) :
    μ = NNReal.sqrt (ideleNorm a) • adeleSelfDualHaar K ↔ ∀ f ∈ adeleSchwartzBruhat K, ∀ x,
      VectorFourier.fourierIntegral ((adeleAddChar K).mulShift a) μ (LinearMap.mul 𝔸[K] 𝔸[K])
        (VectorFourier.fourierIntegral ((adeleAddChar K).mulShift a) μ
          (LinearMap.mul 𝔸[K] 𝔸[K]) f) x = f (-x) := by
  refine ⟨fun h f hf x ↦ h ▸ fourierIntegral_fourierIntegral_mulShift_sqrt_ideleNorm_smul a hf x,
    fun h ↦ ?_⟩
  obtain ⟨f, hf, -, hf0, -⟩ := exists_mem_adeleSchwartzBruhat_nonneg_ne_zero_support_subset
    (Filter.univ_mem (f := nhds (0 : 𝔸[K])))
  exact eq_sqrt_ideleNorm_smul_adeleSelfDualHaar_of_fourierIntegral_fourierIntegral μ a hf
    (fun h0 ↦ hf0 (Complex.ofReal_eq_zero.mp (congrFun h0 0))) (h _ hf)

/-- **The self-dual measure is characterized by Fourier inversion**: an additive Haar measure `μ`
on `𝔸_K` is the self-dual measure exactly when `𝓕_μ (𝓕_μ f) (x) = f (-x)` for every
`f ∈ S(𝔸_K)` and every `x`. -/
theorem eq_adeleSelfDualHaar_iff_fourierIntegral_fourierIntegral (μ : Measure 𝔸[K])
    [μ.IsAddHaarMeasure] :
    μ = adeleSelfDualHaar K ↔ ∀ f ∈ adeleSchwartzBruhat K, ∀ x,
      VectorFourier.fourierIntegral (adeleAddChar K) μ (LinearMap.mul 𝔸[K] 𝔸[K])
        (VectorFourier.fourierIntegral (adeleAddChar K) μ (LinearMap.mul 𝔸[K] 𝔸[K]) f) x =
      f (-x) := by
  simpa using eq_sqrt_ideleNorm_smul_adeleSelfDualHaar_iff_fourierIntegral_fourierIntegral μ 1

end TauCeti.GlobalNumberFields
