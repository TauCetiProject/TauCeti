/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.SelfDual
import TauCeti.NumberTheory.NumberField.Global.Adeles.PontryaginDual

/-!
# The self-dual measure on the adeles for characters trivial on `K`

Let `K` be a number field with adeles `𝔸_K` and standard character `ψ`. Every continuous additive
character of `𝔸_K` is `ψ_a = ψ (a ·)` for exactly one adele `a`
(`existsUnique_eq_adeleAddChar_mulShift`). For an idele `a` the self-dual measure of `ψ_a` is
`‖a‖^(1/2) • adeleSelfDualHaar K`
(`eq_sqrt_ideleNorm_smul_adeleSelfDualHaar_iff_fourierIntegral_fourierIntegral`, in
`TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.SelfDual`). This file shows that it does
not depend on the character when `a ∈ K^×`: for `a = γ ∈ K^×` the product formula `‖γ‖ = 1` shows
that it is `adeleSelfDualHaar K` itself. Since every nontrivial continuous character of `𝔸_K`
trivial on `K` is `ψ_γ` for some `γ ∈ K^×`
(`exists_ne_zero_eq_adeleAddChar_mulShift_algebraMap`), the self-dual measure on `𝔸_K` is the same
for all such characters
(`eq_adeleSelfDualHaar_iff_fourierIntegral_fourierIntegral_of_forall_algebraMap_eq_one`), and its
Fourier transform preserves `S(𝔸_K)` and satisfies inversion.

The corresponding local statements are `AddChar.selfDualMeasure_mulShift_eq_sqrt_smul` at a
finite place (the self-dual measure of `ψ_v (b ·)` is `|b|_v^(1/2)` times that of `ψ_v`) and
`LinearMap.BilinForm.selfDualMeasure_smul` at the real places.

## Main results

All declarations are in the namespace `TauCeti.GlobalNumberFields`.

* `fourierIntegral_fourierIntegral_mulShift_algebraMap_adeleSelfDualHaar`,
  `eq_adeleSelfDualHaar_iff_fourierIntegral_fourierIntegral_mulShift_algebraMap`: for `γ ∈ K^×`
  the self-dual measure of `ψ_γ` is `adeleSelfDualHaar K`.
* `fourierIntegral_fourierIntegral_of_forall_algebraMap_eq_one`,
  `fourierIntegral_mem_adeleSchwartzBruhat_of_forall_algebraMap_eq_one`,
  `eq_adeleSelfDualHaar_iff_fourierIntegral_fourierIntegral_of_forall_algebraMap_eq_one`: for
  every nontrivial continuous character of `𝔸_K` trivial on `K`, the transform preserves
  `S(𝔸_K)`, Fourier inversion holds for `adeleSelfDualHaar K`, and only for it.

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
theorem eq_adeleSelfDualHaar_iff_fourierIntegral_fourierIntegral_mulShift_algebraMap
    (μ : Measure 𝔸[K]) [μ.IsAddHaarMeasure] (γ : Kˣ) :
    μ = adeleSelfDualHaar K ↔ ∀ f ∈ adeleSchwartzBruhat K, ∀ x,
      VectorFourier.fourierIntegral ((adeleAddChar K).mulShift (algebraMap K 𝔸[K] γ)) μ
        (LinearMap.mul 𝔸[K] 𝔸[K])
        (VectorFourier.fourierIntegral ((adeleAddChar K).mulShift (algebraMap K 𝔸[K] γ)) μ
          (LinearMap.mul 𝔸[K] 𝔸[K]) f) x = f (-x) := by
  have h := eq_sqrt_ideleNorm_smul_adeleSelfDualHaar_iff_fourierIntegral_fourierIntegral μ
    (IdeleGroup.unitEmbedding (𝓞 K) K γ)
  rwa [ideleNorm_unitEmbedding, Units.val_one, NNReal.sqrt_one, one_smul,
    IdeleGroup.val_unitEmbedding_apply] at h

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
  obtain ⟨a, ha, rfl⟩ := exists_ne_zero_eq_adeleAddChar_mulShift_algebraMap hχ h1 hK
  exact fourierIntegral_fourierIntegral_mulShift_algebraMap_adeleSelfDualHaar (Units.mk0 a ha) hf x

/-- For a nontrivial continuous additive character `χ` of `𝔸_K` trivial on `K`, the Fourier
transform for `χ` and any additive Haar measure preserves `S(𝔸_K)`. -/
theorem fourierIntegral_mem_adeleSchwartzBruhat_of_forall_algebraMap_eq_one
    (μ : Measure 𝔸[K]) [μ.IsAddHaarMeasure] {χ : AddChar 𝔸[K] Circle} (hχ : Continuous χ)
    (h1 : χ ≠ 1) (hK : ∀ ξ : K, χ (algebraMap K 𝔸[K] ξ) = 1) {f : 𝔸[K] → ℂ}
    (hf : f ∈ adeleSchwartzBruhat K) :
    VectorFourier.fourierIntegral χ μ (LinearMap.mul 𝔸[K] 𝔸[K]) f ∈ adeleSchwartzBruhat K := by
  obtain ⟨a, ha, rfl⟩ := exists_ne_zero_eq_adeleAddChar_mulShift_algebraMap hχ h1 hK
  exact fourierIntegral_mulShift_mem_adeleSchwartzBruhat μ
    (IdeleGroup.unitEmbedding (𝓞 K) K (Units.mk0 a ha)) hf

/-- **The self-dual measure does not depend on the character.** For every nontrivial continuous
additive character `χ` of `𝔸_K` trivial on `K`, an additive Haar measure `μ` on `𝔸_K` is the
self-dual measure `adeleSelfDualHaar K` exactly when Fourier inversion
`𝓕_μ (𝓕_μ f) (x) = f (-x)` for the character `χ` holds on `S(𝔸_K)`. -/
theorem eq_adeleSelfDualHaar_iff_fourierIntegral_fourierIntegral_of_forall_algebraMap_eq_one
    (μ : Measure 𝔸[K]) [μ.IsAddHaarMeasure] {χ : AddChar 𝔸[K] Circle} (hχ : Continuous χ)
    (h1 : χ ≠ 1) (hK : ∀ ξ : K, χ (algebraMap K 𝔸[K] ξ) = 1) :
    μ = adeleSelfDualHaar K ↔ ∀ f ∈ adeleSchwartzBruhat K, ∀ x,
      VectorFourier.fourierIntegral χ μ (LinearMap.mul 𝔸[K] 𝔸[K])
        (VectorFourier.fourierIntegral χ μ (LinearMap.mul 𝔸[K] 𝔸[K]) f) x = f (-x) := by
  obtain ⟨a, ha, rfl⟩ := exists_ne_zero_eq_adeleAddChar_mulShift_algebraMap hχ h1 hK
  exact eq_adeleSelfDualHaar_iff_fourierIntegral_fourierIntegral_mulShift_algebraMap μ
    (Units.mk0 a ha)

end TauCeti.GlobalNumberFields
