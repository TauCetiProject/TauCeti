/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.FundamentalDomain
public import TauCeti.NumberTheory.NumberField.Global.Adeles.LocalAddChar
public import TauCeti.NumberTheory.NumberField.Global.Adeles.NormalizedHaar
public import TauCeti.NumberTheory.NumberField.Global.Adeles.StandardFiniteAdeleHaar
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import TauCeti.RingTheory.Ideal.Norm.AbsNorm

/-!
# The self-dual Haar measure on the adeles of a number field

Let `K` be a number field with discriminant `d_K` and adeles `𝔸_K = K_∞ × 𝔸_f`. At a finite place
`v` the standard character `ψ_v` (`TauCeti.GlobalNumberFields.adicCompletionAddChar`) has the
self-dual measure `N(𝔇_v)^(-1/2) dx_v`, where `dx_v` gives `𝒪_v` mass one; this is `dx_v` for all
but finitely many `v` (`TauCeti.GlobalNumberFields.selfDualMeasure_adicCompletionAddChar`). At
the real places the self-dual measure is Lebesgue measure `dx` and at the complex places it is
`2 dx dy` (`Real.fourierIntegral_fourierIntegral_fourierChar`,
`TauCeti.fourierIntegral_fourierIntegral_complexTraceChar`). The **self-dual measure** on `𝔸_K` is
the product of these local measures: the restricted product (`restrictedAddHaar`) of the
`N(𝔇_v)^(-1/2) dx_v` on `𝔸_f`, times the product of the archimedean ones on `K_∞`.

This file identifies it with the normalized Haar measure `adeleHaar = μ_∞ × μ_f` and shows that it
gives `𝔸_K / K` volume one, while `adeleHaar` gives it volume `|d_K|^(1/2)`.

* The finite part. Since `∏_v N(𝔇_v) = N(𝔇) = |d_K|` (the prime factorization of the norm,
  `Ideal.finprod_pow_count_eq_absNorm`, and `NumberField.absNorm_differentIdeal`), the restricted
  product of the local self-dual measures gives `Ô = ∏_v 𝒪_v` mass `|d_K|^(-1/2)`, so it is
  `|d_K|^(-1/2) μ_f` (`finiteAdeleSelfDualHaar_eq_smul`).
* The infinite part. The normalized measure `μ_∞` is already the product of `dx` at the real
  places and `2 dx dy` at the complex places (`infiniteAdeleHaar_eq_map_pi`).
* So the self-dual measure is `|d_K|^(-1/2) adeleHaar` (`adeleSelfDualHaar_eq_smul`). The
  fundamental domain `F × Ô` has `adeleHaar` measure `|d_K|^(1/2)`: the covolume of `𝓞_K` in
  `K_∞` for `μ_∞` is `|d_K|^(1/2)` and `μ_f(Ô) = 1` (`adeleHaar_adeleFundamentalDomain`,
  `IsAddFundamentalDomain.adeleHaar_eq`). Hence `F × Ô`, and every other measurable
  fundamental domain of `K` in `𝔸_K`, has self-dual measure one
  (`adeleSelfDualHaar_adeleFundamentalDomain`, `IsAddFundamentalDomain.adeleSelfDualHaar_eq_one`),
  and the self-dual measure is the only
  additive Haar measure on `𝔸_K` with this property (`eq_adeleSelfDualHaar_iff`). More
  generally, an additive Haar measure `μ` is `μ(F × Ô) • adeleSelfDualHaar K`
  (`eq_measure_adeleFundamentalDomain_smul_adeleSelfDualHaar`).

The `adeleHaar` covolume `|d_K|^(1/2)` is one exactly when `|d_K| = 1`
(`adeleHaar_adeleFundamentalDomain_eq_one_iff`). Omitting the factor `2` at the complex places, that
is, using Lebesgue measure on the mixed space for `K_∞`, would give `2^{-r₂} |d_K|^(1/2)` instead
(`measure_adeleFundamentalDomain` with `finiteAdeleHaar_integralAdeles`).

## Main definitions

* `TauCeti.GlobalNumberFields.finiteAdeleSelfDualHaar`: the restricted product of the local
  self-dual measures `N(𝔇_v)^(-1/2) dx_v` on `𝔸_f`.
* `TauCeti.GlobalNumberFields.adeleSelfDualHaar`: the self-dual measure `μ_∞ × ∏_v dx_{ψ_v}` on
  `𝔸_K`.

## Main results

* `TauCeti.GlobalNumberFields.finiteAdeleSelfDualHaar_integralAdeles`,
  `TauCeti.GlobalNumberFields.finiteAdeleSelfDualHaar_eq_smul`: the finite self-dual measure gives
  `Ô` mass `|d_K|^(-1/2)` and is `|d_K|^(-1/2) μ_f`.
* `TauCeti.GlobalNumberFields.adeleSelfDualHaar_eq_smul`: the self-dual measure is
  `|d_K|^(-1/2) adeleHaar`.
* `TauCeti.GlobalNumberFields.adeleHaar_adeleFundamentalDomain`,
  `MeasureTheory.IsAddFundamentalDomain.adeleHaar_eq`: `𝔸_K / K` has volume `|d_K|^(1/2)` for the
  normalized Haar measure `adeleHaar`.
* `TauCeti.GlobalNumberFields.adeleHaar_adeleFundamentalDomain_eq_one_iff`: this is `1` exactly
  when `|d_K| = 1`.
* `TauCeti.GlobalNumberFields.adeleSelfDualHaar_eq_prod_volume`: the self-dual measure is
  Lebesgue measure on the mixed space, transported to `K_∞`, times `standardFiniteAdeleHaar`.
* `TauCeti.GlobalNumberFields.adeleSelfDualHaar_adeleFundamentalDomain`,
  `MeasureTheory.IsAddFundamentalDomain.adeleSelfDualHaar_eq_one`: `𝔸_K / K` has
  self-dual volume one.
* `TauCeti.GlobalNumberFields.eq_adeleSelfDualHaar_iff`: the self-dual measure is the unique
  additive Haar measure on `𝔸_K` for which `F × Ô` has mass one.
* `TauCeti.GlobalNumberFields.eq_measure_adeleFundamentalDomain_smul_adeleSelfDualHaar`: every
  additive Haar measure on `𝔸_K` is its mass of `F × Ô` times the self-dual measure.

## References

The product form `adeleSelfDualHaar_eq_prod_volume` is the covolume normalization of
`New.SiegelWeil.siegel_weil_one_vector` in `src/Lib/SiegelWeil/OneVector/SiegelClassSum.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean).

The comparison is adapted from `additiveTamagawaMeasure`,
`additiveTamagawaMeasure_restrictedProduct` and the covolume computation in
`additiveTamagawaMeasure_selfDual`, in `RiemannMasullo/AppA_AlgebraicNT/Sec3.lean` of the
Riemann–Masullo formalization (https://github.com/mccorvie/riemann-masullo). There the adelic
Tamagawa measure is defined as the restricted product of the local self-dual measures and its
self-duality is proved through `ℚ`-coordinates; here it is compared with the normalized Haar
measure `adeleHaar` and the explicit fundamental domain `F × Ô`.

* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, in J. W. S. Cassels and
  A. Fröhlich, eds., *Algebraic Number Theory* (1967), §4.1, Theorem 4.1.4 and its Corollary.
* A. Weil, *Basic Number Theory*, Chapter VII, §2, Proposition 7.
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum MeasureTheory Measure NumberField
  RestrictedProduct TauCeti
open scoped NumberField.AdeleRing NNReal ENNReal

namespace TauCeti.GlobalNumberFields

variable (K : Type*) [Field K] [NumberField K]

/-! ### The finite adeles -/

/-- **The finite self-dual measure**: the restricted product (`restrictedAddHaar`) of the
self-dual measures `N(𝔇_v)^(-1/2) dx_v` of the standard characters `ψ_v` at the finite places, with
respect to the rings of integers `𝒪_v`. It is `|d_K|^(-1/2)` times the normalized Haar measure
`finiteAdeleHaar` (`finiteAdeleSelfDualHaar_eq_smul`). -/
def finiteAdeleSelfDualHaar : Measure 𝔸ᶠ[K] :=
  restrictedAddHaar (G := fun v : HeightOneSpectrum (𝓞 K) ↦ v.adicCompletion K)
    (fun v ↦ v.adicCompletionIntegers K) (fun v ↦ (adicCompletionAddChar K v).selfDualMeasure)
    (eventually_selfDualMeasure_adicCompletionAddChar_adicCompletionIntegers K)

theorem finiteAdeleSelfDualHaar_def :
    finiteAdeleSelfDualHaar K =
      restrictedAddHaar (G := fun v : HeightOneSpectrum (𝓞 K) ↦ v.adicCompletion K)
        (fun v ↦ v.adicCompletionIntegers K) (fun v ↦ (adicCompletionAddChar K v).selfDualMeasure)
        (eventually_selfDualMeasure_adicCompletionAddChar_adicCompletionIntegers K) :=
  (rfl)

instance isAddHaarMeasure_finiteAdeleSelfDualHaar :
    (finiteAdeleSelfDualHaar K).IsAddHaarMeasure :=
  isAddHaarMeasure_restrictedAddHaar _ _ _

/-- **The finite self-dual measure is `|d_K|^(-1/2) μ_f`**: the restricted product of the local
self-dual measures is `|d_K|^(-1/2)` times the Haar measure `finiteAdeleHaar` giving `Ô` mass
one, since `∏_v N(𝔇_v)^(-1/2) = N(𝔇)^(-1/2) = |d_K|^(-1/2)`. -/
theorem finiteAdeleSelfDualHaar_eq_smul :
    finiteAdeleSelfDualHaar K = (NNReal.sqrt ‖discr K‖₊)⁻¹ • finiteAdeleHaar K := by
  have h0 : differentIdeal ℤ (𝓞 K) ≠ ⊥ := differentIdeal_ne_bot
  -- `∏_v N(v)^(d_v) = N(𝔇) = |d_K|`, cast to `ℝ≥0`
  have hN : ∏ᶠ v : HeightOneSpectrum (𝓞 K), (Ideal.absNorm v.asIdeal : ℝ≥0) ^
      (Associates.mk v.asIdeal).count (Associates.mk (differentIdeal ℤ (𝓞 K))).factors =
      (discr K).natAbs := by
    have h := map_finprod (Nat.castRingHom ℝ≥0)
      (Ideal.hasFiniteMulSupport_pow_count (fun v ↦ Nat.card (𝓞 K ⧸ v.asIdeal)) h0)
    rw [Ideal.finprod_pow_count_eq_absNorm h0, absNorm_differentIdeal (K := K)] at h
    simpa [Ideal.absNorm_apply, Submodule.cardQuot_apply] using h.symm
  -- so the local factors `(N(v)^(d_v))^(-1/2)` multiply to `|d_K|^(-1/2)`
  have hc : (NNReal.sqrt ‖discr K‖₊)⁻¹ = ∏ᶠ v : HeightOneSpectrum (𝓞 K),
      ((Ideal.absNorm v.asIdeal : ℝ≥0) ^ (Associates.mk v.asIdeal).count
        (Associates.mk (differentIdeal ℤ (𝓞 K))).factors) ^ (-(1 / 2 : ℝ)) := by
    have h := map_finprod (NNReal.rpowMonoidHom (-(1 / 2 : ℝ)))
      (Ideal.hasFiniteMulSupport_pow_count (fun v ↦ (Ideal.absNorm v.asIdeal : ℝ≥0)) h0)
    simp only [NNReal.rpowMonoidHom_apply] at h
    rw [← h, hN, NNReal.rpow_neg, NNReal.sqrt_eq_rpow]
    congr 2
    ext
    simp [Int.norm_eq_abs]
  rw [hc, finiteAdeleHaar_eq_restrictedAddHaar]
  exact restrictedAddHaar_eq_finprod_smul _ _ _ _ _ _
    fun v ↦ selfDualMeasure_adicCompletionAddChar_eq_smul_localAddHaar

/-- **The finite self-dual mass of `Ô`**: the restricted product of the local self-dual measures
gives the integral finite adeles `Ô = ∏_v 𝒪_v` mass `∏_v N(𝔇_v)^(-1/2) = |d_K|^(-1/2)`. -/
@[simp]
theorem finiteAdeleSelfDualHaar_integralAdeles :
    finiteAdeleSelfDualHaar K (FiniteAdeleRing.integralAdeles (𝓞 K) K) =
      ((NNReal.sqrt ‖discr K‖₊)⁻¹ : ℝ≥0) := by
  simp [finiteAdeleSelfDualHaar_eq_smul]

/-! ### The adeles -/

/-- **The self-dual measure on the adeles** of a number field: the product of the archimedean
self-dual measures `μ_∞` (`dx` at the real places, `2 dx dy` at the complex places,
`infiniteAdeleHaar_eq_map_pi`) and the restricted product `finiteAdeleSelfDualHaar` of the local
self-dual measures `N(𝔇_v)^(-1/2) dx_v` at the finite places. It is `|d_K|^(-1/2) adeleHaar`
(`adeleSelfDualHaar_eq_smul`) and gives `𝔸_K / K` volume one
(`IsAddFundamentalDomain.adeleSelfDualHaar_eq_one`). -/
def adeleSelfDualHaar : Measure 𝔸[K] :=
  (infiniteAdeleHaar K).prod (finiteAdeleSelfDualHaar K)

theorem adeleSelfDualHaar_def :
    adeleSelfDualHaar K = (infiniteAdeleHaar K).prod (finiteAdeleSelfDualHaar K) :=
  (rfl)

/-- `adeleSelfDualHaar` on a box `s × t` is the product of the masses of its two factors. -/
@[simp]
theorem adeleSelfDualHaar_prod (s : Set (InfiniteAdeleRing K))
    (t : Set (FiniteAdeleRing (𝓞 K) K)) :
    adeleSelfDualHaar K (s ×ˢ t) = infiniteAdeleHaar K s * finiteAdeleSelfDualHaar K t := by
  rw [adeleSelfDualHaar_def]
  exact prod_prod s t

instance isAddHaarMeasure_adeleSelfDualHaar : (adeleSelfDualHaar K).IsAddHaarMeasure :=
  inferInstanceAs <| ((infiniteAdeleHaar K).prod (finiteAdeleSelfDualHaar K)).IsAddHaarMeasure

/-- **The self-dual measure is `|d_K|^(-1/2)` times the normalized Haar measure** `adeleHaar`. -/
theorem adeleSelfDualHaar_eq_smul :
    adeleSelfDualHaar K = (NNReal.sqrt ‖discr K‖₊)⁻¹ • adeleHaar K := by
  rw [adeleSelfDualHaar_def, finiteAdeleSelfDualHaar_eq_smul, ENNReal.smul_def,
    Measure.prod_smul_right, adeleHaar_def, ← ENNReal.smul_def]

/-- The discriminant has the same norm in `ℤ` as in `ℝ`. -/
private theorem nnnorm_discr_cast : ‖(discr K : ℝ)‖₊ = ‖discr K‖₊ :=
  NNReal.eq (Int.norm_cast_real _)

open scoped Classical in
/-- The standard finite-adele Haar measure `standardFiniteAdeleHaar` (`2^{r₂} |d_K|^(-1/2) μ_f`) is
`2^{r₂}` times the self-dual measure `finiteAdeleSelfDualHaar` (`|d_K|^(-1/2) μ_f`). -/
private theorem standardFiniteAdeleHaar_eq_smul_finiteAdeleSelfDualHaar :
    standardFiniteAdeleHaar K =
      (2 : ℝ≥0) ^ InfinitePlace.nrComplexPlaces K • finiteAdeleSelfDualHaar K := by
  -- the scalar identity `2^{r₂}/√|d_K| = 2^{r₂} · (√|d_K|)⁻¹`
  have hs : volIntegralAdeles K =
      2 ^ InfinitePlace.nrComplexPlaces K * (NNReal.sqrt ‖discr K‖₊)⁻¹ := by
    rw [volIntegralAdeles_def, nnnorm_discr_cast, div_eq_mul_inv]
  rw [standardFiniteAdeleHaar_def, ← finiteAdeleHaar_def, finiteAdeleSelfDualHaar_eq_smul,
    smul_smul, hs]

open scoped Classical in
/-- `adeleSelfDualHaar` is the product of Lebesgue measure on the mixed space, transported to
`K_∞`, with the standard Haar measure `standardFiniteAdeleHaar` (`2^{r₂} |d_K|^(-1/2) μ_f`); this is
the form in which `measure_adeleFundamentalDomain_eq_one` computes the mass of `F × Ô`. The factor
`2^{r₂}` moves from `infiniteAdeleHaar` to the finite factor
(`standardFiniteAdeleHaar_eq_smul_finiteAdeleSelfDualHaar`). -/
theorem adeleSelfDualHaar_eq_prod_volume :
    adeleSelfDualHaar K =
      ((volume : Measure (mixedEmbedding.mixedSpace K)).map
        (InfiniteAdeleRing.ringEquiv_mixedSpace K).symm).prod (standardFiniteAdeleHaar K) := by
  have he : ((InfiniteAdeleRing.continuousAddEquivMixedSpace K).symm :
      mixedEmbedding.mixedSpace K → InfiniteAdeleRing K) =
      (InfiniteAdeleRing.ringEquiv_mixedSpace K).symm :=
    funext (InfiniteAdeleRing.continuousAddEquivMixedSpace_symm_apply K)
  rw [adeleSelfDualHaar_def, infiniteAdeleHaar_def, he,
    standardFiniteAdeleHaar_eq_smul_finiteAdeleSelfDualHaar, Measure.prod_smul_left,
    ENNReal.smul_def, Measure.prod_smul_right, ENNReal.coe_pow, ENNReal.coe_ofNat]

open scoped Classical in
/-- **`K` has covolume one for the self-dual measure**: the fundamental domain `F × Ô` of `K` in
`𝔸_K` has self-dual measure one. The infinite factor `F` has `μ_∞` mass `|d_K|^(1/2)`, the
covolume of `𝓞_K` (`measure_adeleFundamentalDomain`), and `Ô` has mass `|d_K|^(-1/2)`. -/
@[simp]
theorem adeleSelfDualHaar_adeleFundamentalDomain :
    adeleSelfDualHaar K (adeleFundamentalDomain K) = 1 := by
  rw [adeleSelfDualHaar_eq_prod_volume]
  refine measure_adeleFundamentalDomain_eq_one K _ ?_
  rw [standardFiniteAdeleHaar_integralAdeles, volIntegralAdeles_def, nnnorm_discr_cast,
    ENNReal.coe_div (by simpa using discr_ne_zero K), ENNReal.coe_pow, ENNReal.coe_ofNat]

/-- **`𝔸_K / K` has volume one for the self-dual measure**: every null-measurable fundamental
domain of `K` acting on `𝔸_K` by translation has self-dual measure one. -/
theorem _root_.MeasureTheory.IsAddFundamentalDomain.adeleSelfDualHaar_eq_one {s : Set 𝔸[K]}
    (hs : IsAddFundamentalDomain (AdeleRing.principalSubgroup (𝓞 K) K) s (adeleSelfDualHaar K)) :
    adeleSelfDualHaar K s = 1 :=
  hs.measure_eq_adeleFundamentalDomain.trans (adeleSelfDualHaar_adeleFundamentalDomain K)

open scoped Classical in
/-- **`K` has covolume `|d_K|^(1/2)` for the normalized Haar measure**: the fundamental domain
`F × Ô` of `K` in `𝔸_K` has `adeleHaar` measure `|d_K|^(1/2)`. -/
@[simp]
theorem adeleHaar_adeleFundamentalDomain :
    adeleHaar K (adeleFundamentalDomain K) = NNReal.sqrt ‖discr K‖₊ := by
  have hd : NNReal.sqrt ‖discr K‖₊ ≠ 0 := by simpa using discr_ne_zero K
  have h := adeleSelfDualHaar_adeleFundamentalDomain K
  rw [adeleSelfDualHaar_eq_smul, _root_.smul_apply, ENNReal.smul_def, smul_eq_mul, mul_comm] at h
  simpa [ENNReal.coe_inv hd] using ENNReal.eq_inv_of_mul_eq_one_left h

/-- **`𝔸_K / K` has volume `|d_K|^(1/2)` for the normalized Haar measure**: every null-measurable
fundamental domain of `K` acting on `𝔸_K` by translation has `adeleHaar` measure `|d_K|^(1/2)`. -/
theorem _root_.MeasureTheory.IsAddFundamentalDomain.adeleHaar_eq {s : Set 𝔸[K]}
    (hs : IsAddFundamentalDomain (AdeleRing.principalSubgroup (𝓞 K) K) s (adeleHaar K)) :
    adeleHaar K s = NNReal.sqrt ‖discr K‖₊ :=
  hs.measure_eq_adeleFundamentalDomain.trans (adeleHaar_adeleFundamentalDomain K)

open scoped Classical in
/-- **The normalized covolume is one exactly when `|d_K| = 1`**: the fundamental domain `F × Ô`
has `adeleHaar` measure `|d_K|^(1/2)`, which is `1`, like its self-dual measure, only when
`|d_K| = 1`. -/
theorem adeleHaar_adeleFundamentalDomain_eq_one_iff :
    adeleHaar K (adeleFundamentalDomain K) = 1 ↔ |discr K| = 1 := by
  rw [adeleHaar_adeleFundamentalDomain]
  simp [← NNReal.coe_inj, Int.norm_eq_abs, ← Int.cast_abs]

/-- **The self-dual measure is characterized by covolume one**: an additive Haar measure `μ` on
`𝔸_K` is the self-dual measure exactly when the fundamental domain `F × Ô` of `K` has `μ` mass
one. -/
theorem eq_adeleSelfDualHaar_iff (μ : Measure 𝔸[K]) [μ.IsAddHaarMeasure] :
    μ = adeleSelfDualHaar K ↔ μ (adeleFundamentalDomain K) = 1 := by
  refine ⟨fun h ↦ h ▸ adeleSelfDualHaar_adeleFundamentalDomain K, fun h ↦ ?_⟩
  have h1 := adeleSelfDualHaar_adeleFundamentalDomain K
  exact isAddLeftInvariant_eq_of_apply_eq μ (adeleSelfDualHaar K) (h1 ▸ one_ne_zero)
    (h1 ▸ ENNReal.one_ne_top) (h.trans h1.symm)

variable {K} in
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

end TauCeti.GlobalNumberFields
