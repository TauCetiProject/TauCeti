/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.SelfDual
import TauCeti.Analysis.Fourier.Dilation
import TauCeti.NumberTheory.NumberField.Global.Adeles.PontryaginDual

/-!
# The self-dual measure on the adeles under a change of character

Let `K` be a number field with adeles `𝔸_K` and standard character `ψ`. Every continuous additive
character of `𝔸_K` is `ψ_a = ψ (a ·)` for exactly one adele `a`
(`existsUnique_eq_adeleAddChar_mulShift`). This file computes the self-dual measure of `ψ_a` when
`a` is an idele, and shows that it does not depend on the character when `a ∈ K^×`.

The Fourier transform for `ψ_a` and any measure `μ` is the transform for `ψ` read at `a y`:

`𝓕_{ψ_a, μ} f (y) = 𝓕_{ψ, μ} f (a y)`

(`fourierIntegral_mulShift_adeleAddChar`). For an idele `a` and `f ∈ S(𝔸_K)`, the dilation formula
for the self-dual transform (`adeleSelfDualFourier_comp_mul`) then gives

`𝓕_{ψ_a, μ} (𝓕_{ψ_a, μ} f) (x) = c² ‖a‖⁻¹ • f (-x)`, where `c = μ(𝔸_K / K)`

(`fourierIntegral_fourierIntegral_mulShift_adeleAddChar`). Hence the self-dual measure of `ψ_a`,
the unique Haar measure for which this double transform is `f (-x)`, is `‖a‖^(1/2)` times the
self-dual measure of `ψ` (`eq_sqrt_ideleNorm_smul_adeleSelfDualHaar_iff`). For `a = γ ∈ K^×` the
product formula `‖γ‖ = 1` shows that it is `adeleSelfDualHaar K` itself. Since every nontrivial
continuous character of `𝔸_K` trivial on `K` is `ψ_γ` for some `γ ∈ K^×`
(`exists_ne_zero_eq_adeleAddChar_mulShift_algebraMap`), the self-dual measure on `𝔸_K` is the same
for all such characters (`eq_adeleSelfDualHaar_iff_of_forall_algebraMap_eq_one`), and its Fourier
transform preserves `S(𝔸_K)` and satisfies inversion.

The corresponding local statements are `AddChar.selfDualMeasure_mulShift_eq_sqrt_smul` at a
finite place (the self-dual measure of `ψ_v (b ·)` is `|b|_v^(1/2)` times that of `ψ_v`) and
`LinearMap.BilinForm.selfDualMeasure_smul` at the real places.

## Main results

* `TauCeti.GlobalNumberFields.fourierIntegral_mulShift_adeleAddChar`:
  `𝓕_{ψ_a, μ} f (y) = 𝓕_{ψ, μ} f (a y)` for every adele `a` and measure `μ`.
* `TauCeti.GlobalNumberFields.fourierIntegral_mulShift_mem_adeleSchwartzBruhat`: for an idele `a`
  the transform for `ψ_a` preserves `S(𝔸_K)`.
* `TauCeti.GlobalNumberFields.fourierIntegral_fourierIntegral_mulShift_adeleAddChar`: for an
  idele `a` and a Haar measure `μ`, the double transform for `ψ_a` and `μ` is
  `μ(𝔸_K / K)² ‖a‖⁻¹ • f (-x)`.
* `TauCeti.GlobalNumberFields.fourierIntegral_fourierIntegral_mulShift_sqrt_ideleNorm_smul`,
  `TauCeti.GlobalNumberFields.eq_sqrt_ideleNorm_smul_adeleSelfDualHaar_iff`: the self-dual measure
  of `ψ_a` is `‖a‖^(1/2) • adeleSelfDualHaar K`.
* `TauCeti.GlobalNumberFields.eq_adeleSelfDualHaar_iff_mulShift_algebraMap`: for `γ ∈ K^×` the
  self-dual measure of `ψ_γ` is `adeleSelfDualHaar K`.
* `TauCeti.GlobalNumberFields.fourierIntegral_fourierIntegral_of_forall_algebraMap_eq_one`,
  `TauCeti.GlobalNumberFields.eq_adeleSelfDualHaar_iff_of_forall_algebraMap_eq_one`: for every
  nontrivial continuous character of `𝔸_K` trivial on `K`, Fourier inversion holds for
  `adeleSelfDualHaar K`, and only for it.

## References

* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, in J. W. S. Cassels
  and A. Fröhlich, eds., *Algebraic Number Theory* (1967), §4.1.
* A. Weil, *Basic Number Theory*, Chapter VII, §2.
* Riemann–Masullo (https://github.com/mccorvie/riemann-masullo) works with the standard character
  only (`additiveTamagawaMeasure_selfDual` in `RiemannMasullo/AppA_AlgebraicNT/Sec3.lean`); the
  change of character is not formalized there.
-/

public section
noncomputable section

open IsDedekindDomain MeasureTheory Measure NumberField
open scoped NumberField.AdeleRing NNReal ENNReal

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]

/-! ### The transform for a shifted character -/

/-- **The Fourier transform for the character `ψ (a ·)`** at `y` is the transform for the standard
character `ψ` at `a y`, for every adele `a` and every measure `μ`. -/
theorem fourierIntegral_mulShift_adeleAddChar (μ : Measure 𝔸[K]) (a : 𝔸[K]) (f : 𝔸[K] → ℂ)
    (y : 𝔸[K]) :
    VectorFourier.fourierIntegral ((adeleAddChar K).mulShift a) μ (LinearMap.mul 𝔸[K] 𝔸[K]) f y =
      VectorFourier.fourierIntegral (adeleAddChar K) μ (LinearMap.mul 𝔸[K] 𝔸[K]) f (a * y) := by
  simp only [VectorFourier.fourierIntegral, AddChar.mulShift_apply, LinearMap.mul_apply',
    mul_neg, mul_left_comm a]

/-- For the self-dual measure, the transform for `ψ (a ·)` at `y` is `𝓕_sd f (a y)`. -/
theorem fourierIntegral_mulShift_adeleSelfDualHaar (a : 𝔸[K]) (f : 𝔸[K] → ℂ) (y : 𝔸[K]) :
    VectorFourier.fourierIntegral ((adeleAddChar K).mulShift a) (adeleSelfDualHaar K)
        (LinearMap.mul 𝔸[K] 𝔸[K]) f y =
      adeleSelfDualFourier K f (a * y) := by
  rw [fourierIntegral_mulShift_adeleAddChar, adeleSelfDualFourier_eq_fourierIntegral]

/-- For an idele `a` and any additive Haar measure, the Fourier transform for `ψ (a ·)` preserves
the adelic Schwartz–Bruhat space. -/
theorem fourierIntegral_mulShift_mem_adeleSchwartzBruhat (μ : Measure 𝔸[K]) [μ.IsAddHaarMeasure]
    (a : IdeleGroup (𝓞 K) K) {f : 𝔸[K] → ℂ} (hf : f ∈ adeleSchwartzBruhat K) :
    VectorFourier.fourierIntegral ((adeleAddChar K).mulShift a) μ (LinearMap.mul 𝔸[K] 𝔸[K]) f ∈
      adeleSchwartzBruhat K := by
  set c := (μ (adeleFundamentalDomain K)).toNNReal
  have hμ : μ = c • adeleSelfDualHaar K :=
    eq_measure_adeleFundamentalDomain_smul_adeleSelfDualHaar μ
  have h : VectorFourier.fourierIntegral ((adeleAddChar K).mulShift a) μ
      (LinearMap.mul 𝔸[K] 𝔸[K]) f = ((c : ℝ) : ℂ) • fun y ↦ adeleSelfDualFourier K f (a * y) := by
    ext y
    rw [fourierIntegral_mulShift_adeleAddChar, hμ,
      VectorFourier.fourierIntegral_smul_nnreal_measure, Pi.smul_apply, Pi.smul_apply,
      Complex.coe_smul, adeleSelfDualFourier_eq_fourierIntegral]
  rw [h]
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
  have key (g : 𝔸[K] → ℂ) :
      VectorFourier.fourierIntegral ((adeleAddChar K).mulShift a) (c • adeleSelfDualHaar K)
          (LinearMap.mul 𝔸[K] 𝔸[K]) g =
        ((c : ℝ) : ℂ) • fun y ↦ adeleSelfDualFourier K g ((a : 𝔸[K]) * y) := by
    ext y
    rw [VectorFourier.fourierIntegral_smul_nnreal_measure, Pi.smul_apply, Pi.smul_apply,
      fourierIntegral_mulShift_adeleSelfDualHaar, Complex.coe_smul]
  have hinv : (↑a⁻¹ : 𝔸[K]) * ((a : 𝔸[K]) * x) = x := by
    rw [← mul_assoc, Units.inv_mul, one_mul]
  rw [key, key, Pi.smul_apply, adeleSelfDualFourier_smul, Pi.smul_apply,
    adeleSelfDualFourier_comp_mul a (adeleSelfDualFourier K f), hinv,
    adeleSelfDualFourier_adeleSelfDualFourier hf, ← Complex.coe_smul, smul_smul, smul_smul,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.coe_smul, sq, mul_assoc]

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

/-- **The self-dual measure of `ψ (a ·)` is `‖a‖^(1/2)` times that of `ψ`.** For an idele `a`,
an additive Haar measure `μ` on `𝔸_K` is `‖a‖^(1/2) • adeleSelfDualHaar K` exactly when Fourier
inversion `𝓕_μ (𝓕_μ f) (x) = f (-x)` for the character `ψ (a ·)` holds on `S(𝔸_K)`. -/
theorem eq_sqrt_ideleNorm_smul_adeleSelfDualHaar_iff (μ : Measure 𝔸[K]) [μ.IsAddHaarMeasure]
    (a : IdeleGroup (𝓞 K) K) :
    μ = NNReal.sqrt (ideleNorm a) • adeleSelfDualHaar K ↔ ∀ f ∈ adeleSchwartzBruhat K, ∀ x,
      VectorFourier.fourierIntegral ((adeleAddChar K).mulShift a) μ (LinearMap.mul 𝔸[K] 𝔸[K])
        (VectorFourier.fourierIntegral ((adeleAddChar K).mulShift a) μ
          (LinearMap.mul 𝔸[K] 𝔸[K]) f) x = f (-x) := by
  refine ⟨fun h f hf x ↦ h ▸ fourierIntegral_fourierIntegral_mulShift_sqrt_ideleNorm_smul a hf x,
    fun h ↦ ?_⟩
  obtain ⟨f, hf, hf0⟩ := exists_mem_adeleSchwartzBruhat_ne_zero K
  exact eq_sqrt_ideleNorm_smul_adeleSelfDualHaar_of_fourierIntegral_fourierIntegral μ a hf
    (fun h0 ↦ hf0 (congrFun h0 0)) (h f hf)

/-! ### Characters trivial on `K` -/

/-- **Fourier inversion for `ψ (γ ·)`, `γ ∈ K^×`.** By the product formula the self-dual measure
of `ψ (γ ·)` is the self-dual measure of `ψ`: the double transform for `ψ (γ ·)` and
`adeleSelfDualHaar K` is `f (-x)` on `S(𝔸_K)`. -/
theorem fourierIntegral_fourierIntegral_mulShift_algebraMap_adeleSelfDualHaar (γ : Kˣ)
    {f : 𝔸[K] → ℂ} (hf : f ∈ adeleSchwartzBruhat K) (x : 𝔸[K]) :
    VectorFourier.fourierIntegral ((adeleAddChar K).mulShift (algebraMap K 𝔸[K] γ))
        (adeleSelfDualHaar K) (LinearMap.mul 𝔸[K] 𝔸[K])
        (VectorFourier.fourierIntegral ((adeleAddChar K).mulShift (algebraMap K 𝔸[K] γ))
          (adeleSelfDualHaar K) (LinearMap.mul 𝔸[K] 𝔸[K]) f) x =
      f (-x) := by
  have h := fourierIntegral_fourierIntegral_mulShift_sqrt_ideleNorm_smul
    (IdeleGroup.unitEmbedding (𝓞 K) K γ) hf x
  rwa [ideleNorm_unitEmbedding, Units.val_one, NNReal.sqrt_one, one_smul,
    IdeleGroup.val_unitEmbedding_apply] at h

/-- **The self-dual measure of `ψ (γ ·)`, `γ ∈ K^×`, is the self-dual measure of `ψ`**: an
additive Haar measure `μ` on `𝔸_K` is `adeleSelfDualHaar K` exactly when Fourier inversion
`𝓕_μ (𝓕_μ f) (x) = f (-x)` for the character `ψ (γ ·)` holds on `S(𝔸_K)`. -/
theorem eq_adeleSelfDualHaar_iff_mulShift_algebraMap (μ : Measure 𝔸[K]) [μ.IsAddHaarMeasure]
    (γ : Kˣ) :
    μ = adeleSelfDualHaar K ↔ ∀ f ∈ adeleSchwartzBruhat K, ∀ x,
      VectorFourier.fourierIntegral ((adeleAddChar K).mulShift (algebraMap K 𝔸[K] γ)) μ
        (LinearMap.mul 𝔸[K] 𝔸[K])
        (VectorFourier.fourierIntegral ((adeleAddChar K).mulShift (algebraMap K 𝔸[K] γ)) μ
          (LinearMap.mul 𝔸[K] 𝔸[K]) f) x = f (-x) := by
  have h := eq_sqrt_ideleNorm_smul_adeleSelfDualHaar_iff μ (IdeleGroup.unitEmbedding (𝓞 K) K γ)
  rwa [ideleNorm_unitEmbedding, Units.val_one, NNReal.sqrt_one, one_smul,
    IdeleGroup.val_unitEmbedding_apply] at h

/-- A nontrivial continuous character `χ` of `𝔸_K` trivial on `K` is `ψ (γ ·)` for a unit
`γ ∈ K^×`. -/
private theorem exists_units_eq_adeleAddChar_mulShift {χ : AddChar 𝔸[K] Circle}
    (hχ : Continuous χ) (h1 : χ ≠ 1) (hK : ∀ ξ : K, χ (algebraMap K 𝔸[K] ξ) = 1) :
    ∃ γ : Kˣ, χ = (adeleAddChar K).mulShift (algebraMap K 𝔸[K] γ) := by
  obtain ⟨a, ha, rfl⟩ := exists_ne_zero_eq_adeleAddChar_mulShift_algebraMap hχ h1 hK
  exact ⟨Units.mk0 a ha, rfl⟩

/-- **Fourier inversion for every character trivial on `K`.** For a nontrivial continuous
additive character `χ` of `𝔸_K` trivial on `K`, the double transform for `χ` and the self-dual
measure `adeleSelfDualHaar K` is `f (-x)` on `S(𝔸_K)`. -/
theorem fourierIntegral_fourierIntegral_of_forall_algebraMap_eq_one
    {χ : AddChar 𝔸[K] Circle} (hχ : Continuous χ) (h1 : χ ≠ 1)
    (hK : ∀ ξ : K, χ (algebraMap K 𝔸[K] ξ) = 1) {f : 𝔸[K] → ℂ}
    (hf : f ∈ adeleSchwartzBruhat K) (x : 𝔸[K]) :
    VectorFourier.fourierIntegral χ (adeleSelfDualHaar K) (LinearMap.mul 𝔸[K] 𝔸[K])
        (VectorFourier.fourierIntegral χ (adeleSelfDualHaar K) (LinearMap.mul 𝔸[K] 𝔸[K]) f) x =
      f (-x) := by
  obtain ⟨γ, rfl⟩ := exists_units_eq_adeleAddChar_mulShift hχ h1 hK
  exact fourierIntegral_fourierIntegral_mulShift_algebraMap_adeleSelfDualHaar γ hf x

/-- For a nontrivial continuous additive character `χ` of `𝔸_K` trivial on `K`, the Fourier
transform for `χ` and any additive Haar measure preserves `S(𝔸_K)`. -/
theorem fourierIntegral_mem_adeleSchwartzBruhat_of_forall_algebraMap_eq_one
    (μ : Measure 𝔸[K]) [μ.IsAddHaarMeasure] {χ : AddChar 𝔸[K] Circle} (hχ : Continuous χ)
    (h1 : χ ≠ 1) (hK : ∀ ξ : K, χ (algebraMap K 𝔸[K] ξ) = 1) {f : 𝔸[K] → ℂ}
    (hf : f ∈ adeleSchwartzBruhat K) :
    VectorFourier.fourierIntegral χ μ (LinearMap.mul 𝔸[K] 𝔸[K]) f ∈ adeleSchwartzBruhat K := by
  obtain ⟨γ, rfl⟩ := exists_units_eq_adeleAddChar_mulShift hχ h1 hK
  exact fourierIntegral_mulShift_mem_adeleSchwartzBruhat μ (IdeleGroup.unitEmbedding (𝓞 K) K γ) hf

/-- **The self-dual measure does not depend on the character.** For every nontrivial continuous
additive character `χ` of `𝔸_K` trivial on `K`, an additive Haar measure `μ` on `𝔸_K` is the
self-dual measure `adeleSelfDualHaar K` exactly when Fourier inversion
`𝓕_μ (𝓕_μ f) (x) = f (-x)` for the character `χ` holds on `S(𝔸_K)`. -/
theorem eq_adeleSelfDualHaar_iff_of_forall_algebraMap_eq_one (μ : Measure 𝔸[K])
    [μ.IsAddHaarMeasure] {χ : AddChar 𝔸[K] Circle} (hχ : Continuous χ) (h1 : χ ≠ 1)
    (hK : ∀ ξ : K, χ (algebraMap K 𝔸[K] ξ) = 1) :
    μ = adeleSelfDualHaar K ↔ ∀ f ∈ adeleSchwartzBruhat K, ∀ x,
      VectorFourier.fourierIntegral χ μ (LinearMap.mul 𝔸[K] 𝔸[K])
        (VectorFourier.fourierIntegral χ μ (LinearMap.mul 𝔸[K] 𝔸[K]) f) x = f (-x) := by
  obtain ⟨γ, rfl⟩ := exists_units_eq_adeleAddChar_mulShift hχ h1 hK
  exact eq_adeleSelfDualHaar_iff_mulShift_algebraMap μ γ

end TauCeti.GlobalNumberFields
