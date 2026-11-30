/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.SchwartzBruhat
public import TauCeti.NumberTheory.NumberField.Global.Adeles.SelfDualHaar
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.MeasureTheory.Measure.Haar.Unique

/-!
# Fourier inversion for the self-dual measure on the adeles

Let `K` be a number field with discriminant `d_K` and adeles `𝔸_K`, with standard character `ψ`.
The adelic Fourier transform `adeleFourier` of
`TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.SchwartzBruhat` is taken for the
normalized Haar measure `adeleHaar` and satisfies `𝓕 (𝓕 f) (x) = |d_K| • f (-x)` on the adelic
Schwartz–Bruhat space `S(𝔸_K)`. This file takes the transform

`𝓕_sd f (y) = ∫ ψ (-x y) f (x) dx`

for the self-dual measure `dx = adeleSelfDualHaar K = |d_K|^(-1/2) adeleHaar`
(`adeleSelfDualFourier`) and shows that it is the normalization for which Fourier inversion holds
with constant one: `𝓕_sd (𝓕_sd f) (x) = f (-x)` for `f ∈ S(𝔸_K)`.

More generally, an additive Haar measure `μ` on `𝔸_K` is `c • adeleSelfDualHaar K` with
`c = μ(𝔸_K / K)` the covolume of `K`, and the transform for `μ` then satisfies
`𝓕_μ (𝓕_μ f) (x) = c² • f (-x)`. So `adeleSelfDualHaar K` is the only Haar measure for which
the double transform of some nonzero Schwartz–Bruhat function is `f (-x)`.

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
* `TauCeti.GlobalNumberFields.adeleSchwartzBruhatSelfDualFourier_pow_four`: the self-dual
  transform has order dividing four on `S(𝔸_K)`.
* `TauCeti.GlobalNumberFields.fourierIntegral_fourierIntegral_adeleAddChar`: for an
  additive Haar measure `μ`, the double transform is `μ(𝔸_K / K)² • f (-x)`.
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

/-- Scaling the measure by `c` scales the adelic Fourier integral by `c`. -/
private theorem fourierIntegral_smul_measure (μ : Measure 𝔸[K]) (c : ℝ≥0) (f : 𝔸[K] → ℂ) :
    VectorFourier.fourierIntegral (adeleAddChar K) (c • μ) (LinearMap.mul 𝔸[K] 𝔸[K]) f =
      (c : ℝ) • VectorFourier.fourierIntegral (adeleAddChar K) μ (LinearMap.mul 𝔸[K] 𝔸[K]) f := by
  ext y
  simp only [VectorFourier.fourierIntegral, integral_smul_nnreal_measure, Pi.smul_apply,
    NNReal.smul_def]

/-! ### The self-dual transform -/

variable (K) in
/-- **The adelic Fourier transform for the self-dual measure**:
`𝓕_sd f (y) = ∫ ψ (-x y) f (x) dx`, where `ψ` is the standard character of `𝔸_K` and `dx` is the
self-dual measure `adeleSelfDualHaar K`. It is `|d_K|^(-1/2)` times the transform `adeleFourier`
for the normalized measure (`adeleSelfDualFourier_eq_smul`). -/
def adeleSelfDualFourier (f : 𝔸[K] → ℂ) : 𝔸[K] → ℂ :=
  VectorFourier.fourierIntegral (adeleAddChar K) (adeleSelfDualHaar K) (LinearMap.mul 𝔸[K] 𝔸[K]) f

theorem adeleSelfDualFourier_apply (f : 𝔸[K] → ℂ) (y : 𝔸[K]) :
    adeleSelfDualFourier K f y = ∫ x, adeleAddChar K (-(x * y)) • f x ∂adeleSelfDualHaar K :=
  (rfl)

/-- **The self-dual transform is `|d_K|^(-1/2)` times the transform for `adeleHaar`.** -/
theorem adeleSelfDualFourier_eq_smul (f : 𝔸[K] → ℂ) :
    adeleSelfDualFourier K f = (√|(discr K : ℝ)|)⁻¹ • adeleFourier K f := by
  have h : (((NNReal.sqrt ‖discr K‖₊)⁻¹ : ℝ≥0) : ℝ) = (√|(discr K : ℝ)|)⁻¹ := by
    rw [NNReal.coe_inv, Real.coe_sqrt, coe_nnNorm, Int.norm_eq_abs]
  ext y
  rw [Pi.smul_apply, adeleSelfDualFourier_apply, adeleFourier_apply, adeleSelfDualHaar_eq_smul,
    integral_smul_nnreal_measure, NNReal.smul_def, h]

/-- Pointwise form of `adeleSelfDualFourier_eq_smul`. -/
theorem adeleSelfDualFourier_apply_eq_smul (f : 𝔸[K] → ℂ) (y : 𝔸[K]) :
    adeleSelfDualFourier K f y = (√|(discr K : ℝ)|)⁻¹ • adeleFourier K f y := by
  rw [adeleSelfDualFourier_eq_smul, Pi.smul_apply]

/-- `√|d_K|` is nonzero. -/
private theorem sqrt_abs_discr_ne_zero : √|(discr K : ℝ)| ≠ 0 :=
  Real.sqrt_ne_zero'.mpr (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K)))

/-- The self-dual transform is additive on integrable functions. -/
theorem adeleSelfDualFourier_add {f g : 𝔸[K] → ℂ} (hf : Integrable f (adeleHaar K))
    (hg : Integrable g (adeleHaar K)) :
    adeleSelfDualFourier K (f + g) = adeleSelfDualFourier K f + adeleSelfDualFourier K g := by
  simp only [adeleSelfDualFourier_eq_smul, adeleFourier_add hf hg, smul_add]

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
theorem adeleSelfDualFourier_adeleSelfDualFourier {f : 𝔸[K] → ℂ}
    (hf : f ∈ adeleSchwartzBruhat K) (x : 𝔸[K]) :
    adeleSelfDualFourier K (adeleSelfDualFourier K f) x = f (-x) := by
  have hs := sqrt_abs_discr_ne_zero (K := K)
  have hsq : (√|(discr K : ℝ)|)⁻¹ * (√|(discr K : ℝ)|)⁻¹ * |(discr K : ℝ)| = 1 := by
    rw [← mul_inv, Real.mul_self_sqrt (abs_nonneg _), inv_mul_cancel₀ (by simpa using hs)]
  rw [adeleSelfDualFourier_apply_eq_smul, adeleSelfDualFourier_eq_smul,
    ← Complex.coe_smul _ (adeleFourier K f), adeleFourier_smul, Pi.smul_apply,
    adeleFourier_adeleFourier hf, Complex.coe_smul, smul_smul, smul_smul, hsq, one_smul]

variable (K) in
/-- The self-dual transform on `S(𝔸_K)`, as a `ℂ`-linear endomorphism. -/
private def adeleSchwartzBruhatSelfDualFourierₗ :
    adeleSchwartzBruhat K →ₗ[ℂ] adeleSchwartzBruhat K where
  toFun f := ⟨adeleSelfDualFourier K f, adeleSelfDualFourier_mem_adeleSchwartzBruhat f.property⟩
  map_add' f g := Subtype.ext (adeleSelfDualFourier_add
    (integrable_of_mem_adeleSchwartzBruhat f.property)
    (integrable_of_mem_adeleSchwartzBruhat g.property))
  map_smul' c f := Subtype.ext (adeleSelfDualFourier_smul (K := K) c (f : 𝔸[K] → ℂ))

@[simp]
private theorem coe_adeleSchwartzBruhatSelfDualFourierₗ (f : adeleSchwartzBruhat K) :
    (adeleSchwartzBruhatSelfDualFourierₗ K f : 𝔸[K] → ℂ) = adeleSelfDualFourier K f :=
  (rfl)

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
    (adeleSchwartzBruhatSelfDualFourier K f : 𝔸[K] → ℂ) = adeleSelfDualFourier K f :=
  (rfl)

/-- On `S(𝔸_K)` the square of the self-dual transform is `f ↦ (x ↦ f (-x))`. -/
theorem adeleSchwartzBruhatSelfDualFourier_apply_apply (f : adeleSchwartzBruhat K) (x : 𝔸[K]) :
    (adeleSchwartzBruhatSelfDualFourier K (adeleSchwartzBruhatSelfDualFourier K f) : 𝔸[K] → ℂ) x =
      (f : 𝔸[K] → ℂ) (-x) := by
  simp only [coe_adeleSchwartzBruhatSelfDualFourier,
    adeleSelfDualFourier_adeleSelfDualFourier f.property]

/-- **The self-dual transform has order dividing four on `S(𝔸_K)`.** -/
theorem adeleSchwartzBruhatSelfDualFourier_pow_four :
    adeleSchwartzBruhatSelfDualFourier K ^ 4 = 1 :=
  LinearEquiv.ext fun f ↦ by
    simp only [pow_succ, pow_zero, one_mul, mul_apply_eq_comp]
    exact adeleSchwartzBruhatSelfDualFourierₗ_four f

/-! ### Other Haar measures -/

/-- An additive Haar measure on `𝔸_K` is `μ(𝔸_K / K)` times the self-dual measure, where
`μ(𝔸_K / K)` is the mass of the fundamental domain `F × Ô` of `K`. -/
theorem eq_measure_adeleFundamentalDomain_smul_adeleSelfDualHaar (μ : Measure 𝔸[K])
    [μ.IsAddHaarMeasure] :
    μ = (μ (adeleFundamentalDomain K)).toNNReal • adeleSelfDualHaar K := by
  have h := isAddLeftInvariant_eq_smul μ (adeleSelfDualHaar K)
  have hc : (μ (adeleFundamentalDomain K)).toNNReal =
      addHaarScalarFactor μ (adeleSelfDualHaar K) := by
    conv_lhs => rw [h]
    simp
  rw [hc]
  exact h

/-- **Fourier inversion for an arbitrary Haar measure.** For an additive Haar measure `μ` on
`𝔸_K` and `f ∈ S(𝔸_K)`, the double transform for `μ` is `c² • f (-x)`, where `c = μ(𝔸_K / K)` is
the mass of the fundamental domain `F × Ô` of `K`. -/
theorem fourierIntegral_fourierIntegral_adeleAddChar (μ : Measure 𝔸[K])
    [μ.IsAddHaarMeasure] {f : 𝔸[K] → ℂ} (hf : f ∈ adeleSchwartzBruhat K) (x : 𝔸[K]) :
    VectorFourier.fourierIntegral (adeleAddChar K) μ (LinearMap.mul 𝔸[K] 𝔸[K])
        (VectorFourier.fourierIntegral (adeleAddChar K) μ (LinearMap.mul 𝔸[K] 𝔸[K]) f) x =
      (μ (adeleFundamentalDomain K)).toReal ^ 2 • f (-x) := by
  set c := (μ (adeleFundamentalDomain K)).toNNReal
  have hμ : μ = c • adeleSelfDualHaar K :=
    eq_measure_adeleFundamentalDomain_smul_adeleSelfDualHaar μ
  have key (g : 𝔸[K] → ℂ) :
      VectorFourier.fourierIntegral (adeleAddChar K) μ (LinearMap.mul 𝔸[K] 𝔸[K]) g =
        ((c : ℝ) : ℂ) • adeleSelfDualFourier K g := by
    rw [hμ, fourierIntegral_smul_measure, Complex.coe_smul]
    rfl
  rw [key, key, adeleSelfDualFourier_smul, Pi.smul_apply, Pi.smul_apply,
    adeleSelfDualFourier_adeleSelfDualFourier hf, smul_smul, ← Complex.ofReal_mul, Complex.coe_smul,
    ← sq, ENNReal.coe_toNNReal_eq_toReal]

/-- There is a Schwartz–Bruhat function that does not vanish at `0`: `φ ⊗ 1_Ô` with `φ` a smooth
compactly supported bump on the mixed space with `φ 0 = 1`. -/
private theorem exists_mem_adeleSchwartzBruhat_ne_zero :
    ∃ f ∈ adeleSchwartzBruhat K, f 0 ≠ 0 := by
  classical
  obtain ⟨u, -, hu, hsm, -, hu0⟩ := exists_contDiff_tsupport_subset (n := ⊤)
    (Filter.univ_mem (f := nhds (0 : mixedSpace K)))
  let φ : 𝓢(mixedSpace K, ℂ) :=
    (hu.comp_left (g := Complex.ofRealCLM) rfl).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hsm)
  let L : OpenAddSubgroup 𝔸f :=
    ⟨(FiniteAdeleRing.integralAdeles (𝓞 K) K).toSubring.toAddSubgroup,
      FiniteAdeleRing.isOpen_integralAdeles (𝓞 K) K⟩
  refine ⟨_, adeleTensor_indicator_mem_adeleSchwartzBruhat φ (L := L)
    FiniteAdeleRing.isCompact_integralAdeles 0, ?_⟩
  have h1 : (0 : 𝔸[K]).1 = 0 := rfl
  have h2 : (0 : 𝔸[K]).2 = 0 := rfl
  rw [adeleTensor_apply, h1, h2, map_zero, sub_zero,
    Set.indicator_of_mem (show (0 : 𝔸f) ∈ (L : Set 𝔸f) from zero_mem L)]
  simp [φ, hu0]

/-- **Uniqueness of the self-dual measure.** If an additive Haar measure `μ` on `𝔸_K` satisfies
Fourier inversion with constant one, `𝓕_μ (𝓕_μ f) (x) = f (-x)` for all `x`, for one nonzero
`f ∈ S(𝔸_K)`, then `μ` is the self-dual measure. -/
theorem eq_adeleSelfDualHaar_of_fourierIntegral_fourierIntegral (μ : Measure 𝔸[K])
    [μ.IsAddHaarMeasure] {f : 𝔸[K] → ℂ} (hf : f ∈ adeleSchwartzBruhat K) (hf0 : f ≠ 0)
    (h : ∀ x, VectorFourier.fourierIntegral (adeleAddChar K) μ (LinearMap.mul 𝔸[K] 𝔸[K])
        (VectorFourier.fourierIntegral (adeleAddChar K) μ (LinearMap.mul 𝔸[K] 𝔸[K]) f) x =
      f (-x)) :
    μ = adeleSelfDualHaar K := by
  obtain ⟨x, hx⟩ : ∃ x, f (-x) ≠ 0 := by
    by_contra! H
    exact hf0 (funext fun x ↦ by simpa using H (-x))
  have h1 := h x
  rw [fourierIntegral_fourierIntegral_adeleAddChar μ hf] at h1
  have hc : (μ (adeleFundamentalDomain K)).toReal ^ 2 = 1 :=
    (smul_left_injective ℝ hx).eq_iff.mp (h1.trans (one_smul ℝ (f (-x))).symm)
  have hc' : (μ (adeleFundamentalDomain K)).toReal = 1 :=
    (pow_eq_one_iff_of_nonneg ENNReal.toReal_nonneg two_ne_zero).mp hc
  rw [eq_adeleSelfDualHaar_iff]
  have hne : μ (adeleFundamentalDomain K) ≠ ∞ := by
    intro htop
    simp [htop] at hc'
  rw [← ENNReal.ofReal_toReal hne, hc', ENNReal.ofReal_one]

/-- **The self-dual measure is characterized by Fourier inversion**: an additive Haar measure `μ`
on `𝔸_K` is the self-dual measure exactly when `𝓕_μ (𝓕_μ f) (x) = f (-x)` for every
`f ∈ S(𝔸_K)` and every `x`. -/
theorem eq_adeleSelfDualHaar_iff_fourierIntegral_fourierIntegral (μ : Measure 𝔸[K])
    [μ.IsAddHaarMeasure] :
    μ = adeleSelfDualHaar K ↔ ∀ f ∈ adeleSchwartzBruhat K, ∀ x,
      VectorFourier.fourierIntegral (adeleAddChar K) μ (LinearMap.mul 𝔸[K] 𝔸[K])
        (VectorFourier.fourierIntegral (adeleAddChar K) μ (LinearMap.mul 𝔸[K] 𝔸[K]) f) x =
      f (-x) := by
  refine ⟨fun h f hf x ↦ h ▸ adeleSelfDualFourier_adeleSelfDualFourier hf x, fun h ↦ ?_⟩
  obtain ⟨f, hf, hf0⟩ := exists_mem_adeleSchwartzBruhat_ne_zero (K := K)
  exact eq_adeleSelfDualHaar_of_fourierIntegral_fourierIntegral μ hf
    (fun h0 ↦ hf0 (congrFun h0 0)) (h f hf)

end TauCeti.GlobalNumberFields
