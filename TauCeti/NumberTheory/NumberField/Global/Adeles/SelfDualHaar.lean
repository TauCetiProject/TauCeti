/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import TauCeti.NumberTheory.NumberField.Global.Adeles.FundamentalDomain
public import TauCeti.NumberTheory.NumberField.Global.Adeles.LocalAddChar
public import TauCeti.NumberTheory.NumberField.Global.Adeles.NormalizedHaar

/-!
# The self-dual Haar measure on the adeles of a number field

Let `K` be a number field with discriminant `d_K` and adeles `𝔸_K = K_∞ × 𝔸_f`. At a finite place
`v` the standard character `ψ_v` (`TauCeti.GlobalNumberFields.adicCompletionAddChar`) has the
self-dual measure `N(𝔇_v)^(-1/2) dx_v`, where `dx_v` gives `𝒪_v` mass one; this is `dx_v` for all
but finitely many `v` (`TauCeti.GlobalNumberFields.selfDualMeasure_adicCompletionAddChar`). At
the real places the self-dual measure is Lebesgue measure `dx` and at the complex places it is
`2 dx dy` (`Real.fourierIntegral_fourierIntegral_fourierChar`,
`TauCeti.fourierIntegral_fourierIntegral_complexTraceChar`). The **self-dual measure** on `𝔸_K` is
the product of these local measures (AnalyticNumberTheoryPartII §5.3h): the restricted product
(§5.3f) of the `N(𝔇_v)^(-1/2) dx_v` on `𝔸_f`, times the product of the archimedean ones on `K_∞`.

This file identifies it with the normalized Haar measure `adeleHaar = μ_∞ × μ_f` and shows that it
gives `𝔸_K / K` volume one.

* The finite part. Since `∏_v N(𝔇_v) = N(𝔇) = |d_K|`, the restricted product of the local
  self-dual measures gives `Ô = ∏_v 𝒪_v` mass `|d_K|^(-1/2)`, so it is `|d_K|^(-1/2) μ_f`
  (`finiteAdeleSelfDualHaar_eq_smul`).
* The infinite part. The normalized measure `μ_∞` is already the product of `dx` at the real
  places and `2 dx dy` at the complex places (`infiniteAdeleHaar_eq_map_pi`).
* So the self-dual measure is `|d_K|^(-1/2) adeleHaar` (`adeleSelfDualHaar_eq_smul`). The
  fundamental domain `F × Ô` has `adeleHaar` measure `|d_K|^(1/2)`: the covolume of `𝓞_K` in
  `K_∞` for `μ_∞` is `|d_K|^(1/2)` and `μ_f(Ô) = 1`. Hence `F × Ô`, and every other measurable
  fundamental domain of `K` in `𝔸_K`, has self-dual measure one
  (`adeleSelfDualHaar_adeleFundamentalDomain`, `IsAddFundamentalDomain.adeleSelfDualHaar_eq_one`),
  and the self-dual measure is the only
  additive Haar measure on `𝔸_K` with this property (`eq_adeleSelfDualHaar_iff`).

## Main definitions

* `TauCeti.GlobalNumberFields.finiteAdeleSelfDualHaar`: the restricted product of the local
  self-dual measures `N(𝔇_v)^(-1/2) dx_v` on `𝔸_f`.
* `TauCeti.GlobalNumberFields.adeleSelfDualHaar`: the self-dual measure `μ_∞ × ∏_v dx_{ψ_v}` on
  `𝔸_K`.

## Main results

* `TauCeti.GlobalNumberFields.finprod_absNorm_pow_count_differentIdeal`: `∏_v N(v)^(d_v) = |d_K|`,
  with `d_v` the `v`-adic order of the different.
* `TauCeti.GlobalNumberFields.finiteAdeleSelfDualHaar_integralAdeles`,
  `TauCeti.GlobalNumberFields.finiteAdeleSelfDualHaar_eq_smul`: the finite self-dual measure gives
  `Ô` mass `|d_K|^(-1/2)` and is `|d_K|^(-1/2) μ_f`.
* `TauCeti.GlobalNumberFields.infiniteAdeleHaar_eq_map_pi`: `μ_∞` is the product of `dx` at the real
  places and `2 dx dy` at the complex places.
* `TauCeti.GlobalNumberFields.adeleSelfDualHaar_eq_smul`: the self-dual measure is
  `|d_K|^(-1/2) adeleHaar`.
* `TauCeti.GlobalNumberFields.adeleSelfDualHaar_adeleFundamentalDomain`,
  `MeasureTheory.IsAddFundamentalDomain.adeleSelfDualHaar_eq_one`: `𝔸_K / K` has
  self-dual volume one.
* `TauCeti.GlobalNumberFields.eq_adeleSelfDualHaar_iff`: the self-dual measure is the unique
  additive Haar measure on `𝔸_K` for which `F × Ô` has mass one.

## References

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

/-! ### The norm of the different -/

/-- **The norm of the different as a product over the finite places**: `∏_v N(v)^(d_v) = |d_K|`,
where `d_v` is the exponent of `v` in the different `𝔇` of `K / ℚ`. This is the factorization of
`𝔇` into prime powers together with Mathlib's `N(𝔇) = |d_K|` (`NumberField.absNorm_differentIdeal`).
-/
theorem finprod_absNorm_pow_count_differentIdeal :
    ∏ᶠ v : HeightOneSpectrum (𝓞 K), Ideal.absNorm v.asIdeal ^
        (Associates.mk v.asIdeal).count (Associates.mk (differentIdeal ℤ (𝓞 K))).factors =
      (discr K).natAbs := by
  have h0 : differentIdeal ℤ (𝓞 K) ≠ 0 := differentIdeal_ne_bot
  rw [← absNorm_differentIdeal (K := K) (𝒪 := 𝓞 K)]
  conv_rhs => rw [← Ideal.finprod_heightOneSpectrum_factorization h0]
  rw [map_finprod _ (Ideal.hasFiniteMulSupport h0)]
  simp only [maxPowDividing, map_pow]

/-- The function `v ↦ N(v)^(d_v)` has finite multiplicative support. -/
theorem hasFiniteMulSupport_absNorm_pow_count_differentIdeal :
    Function.HasFiniteMulSupport fun v : HeightOneSpectrum (𝓞 K) ↦ Ideal.absNorm v.asIdeal ^
      (Associates.mk v.asIdeal).count (Associates.mk (differentIdeal ℤ (𝓞 K))).factors := by
  refine Set.Finite.subset (Ideal.hasFiniteMulSupport (R := 𝓞 K)
    (differentIdeal_ne_bot : differentIdeal ℤ (𝓞 K) ≠ ⊥))
    fun v hv h ↦ hv ?_
  simp only [maxPowDividing] at h
  simp [← map_pow, h]

/-- **The finite product of the local factors `N(𝔇_v)^(-1/2)` is `|d_K|^(-1/2)`.** -/
theorem finprod_absNorm_pow_count_differentIdeal_rpow :
    ∏ᶠ v : HeightOneSpectrum (𝓞 K), ((Ideal.absNorm v.asIdeal ^
        (Associates.mk v.asIdeal).count (Associates.mk (differentIdeal ℤ (𝓞 K))).factors : ℕ) :
        ℝ≥0) ^ (-(1 / 2 : ℝ)) =
      (NNReal.sqrt ‖discr K‖₊)⁻¹ := by
  have hn := hasFiniteMulSupport_absNorm_pow_count_differentIdeal K
  have hcast : Function.HasFiniteMulSupport fun v : HeightOneSpectrum (𝓞 K) ↦
      ((Ideal.absNorm v.asIdeal ^ (Associates.mk v.asIdeal).count
        (Associates.mk (differentIdeal ℤ (𝓞 K))).factors : ℕ) : ℝ≥0) :=
    hn.subset (Function.mulSupport_comp_subset Nat.cast_one _)
  have h := (map_finprod (NNReal.rpowMonoidHom (-(1 / 2 : ℝ))) hcast).symm
  simp only [NNReal.rpowMonoidHom_apply] at h
  have h2 := map_finprod (Nat.castRingHom ℝ≥0) hn
  simp only [Nat.coe_castRingHom] at h2
  rw [h, ← h2, finprod_absNorm_pow_count_differentIdeal, NNReal.rpow_neg, NNReal.sqrt_eq_rpow]
  congr 2
  ext
  simp [Int.norm_eq_abs]

open scoped nonZeroDivisors in
/-- **The local self-dual factor.** The self-dual measure of `ψ_v` is `(N(v)^(d_v))^(-1/2)` times
the Haar measure `dx_v` giving `𝒪_v` mass one. This restates
`selfDualMeasure_adicCompletionAddChar` with a scalar in `ℝ≥0`. -/
theorem selfDualMeasure_adicCompletionAddChar_eq_smul_localAddHaar
    (v : HeightOneSpectrum (𝓞 K)) :
    (adicCompletionAddChar K v).selfDualMeasure =
      (((Ideal.absNorm v.asIdeal ^ (Associates.mk v.asIdeal).count
        (Associates.mk (differentIdeal ℤ (𝓞 K))).factors : ℕ) : ℝ≥0) ^ (-(1 / 2 : ℝ))) •
        localAddHaar (v.adicCompletion K) := by
  have hN : (Ideal.absNorm v.asIdeal : ℝ≥0) ≠ 0 := by
    simpa using (Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors).2
      (mem_nonZeroDivisors_of_ne_zero v.ne_bot)
  rw [selfDualMeasure_adicCompletionAddChar, localAddHaar_def,
    FractionalIdeal.count_coeIdeal K v differentIdeal_ne_bot, ENNReal.smul_def]
  congr 1
  rw [Nat.cast_pow, ← NNReal.rpow_natCast, ← NNReal.rpow_mul, ENNReal.coe_rpow_of_ne_zero hN]
  congr 1
  simp [div_eq_mul_inv]

/-! ### The finite adeles -/

/-- The local self-dual measures give `𝒪_v` mass one for all but finitely many `v`. -/
theorem eventually_selfDualMeasure_adicCompletionAddChar_adicCompletionIntegers :
    ∀ᶠ v : HeightOneSpectrum (𝓞 K) in Filter.cofinite,
      (adicCompletionAddChar K v).selfDualMeasure (v.adicCompletionIntegers K) = 1 := by
  filter_upwards [eventually_selfDualMeasure_adicCompletionAddChar_eq K] with v hv
  rw [hv.2, ← localAddHaar_def]
  exact v.localAddHaar_adicCompletionIntegers

/-- **The finite self-dual measure**: the restricted product (§5.3f) of the self-dual measures
`N(𝔇_v)^(-1/2) dx_v` of the standard characters `ψ_v` at the finite places, with respect to the
rings of integers `𝒪_v`. It is `|d_K|^(-1/2)` times the normalized Haar measure `finiteAdeleHaar`
(`finiteAdeleSelfDualHaar_eq_smul`). -/
def finiteAdeleSelfDualHaar : Measure 𝔸ᶠ[K] :=
  restrictedAddHaar (G := fun v : HeightOneSpectrum (𝓞 K) ↦ v.adicCompletion K)
    (fun v ↦ v.adicCompletionIntegers K) (fun v ↦ (adicCompletionAddChar K v).selfDualMeasure)
    (eventually_selfDualMeasure_adicCompletionAddChar_adicCompletionIntegers K)

instance isAddHaarMeasure_finiteAdeleSelfDualHaar :
    (finiteAdeleSelfDualHaar K).IsAddHaarMeasure :=
  isAddHaarMeasure_restrictedAddHaar _ _ _

/-- **The finite self-dual measure is `|d_K|^(-1/2) μ_f`**: the restricted product of the local
self-dual measures is `|d_K|^(-1/2)` times the Haar measure `finiteAdeleHaar` giving `Ô` mass
one, since `∏_v N(𝔇_v)^(-1/2) = N(𝔇)^(-1/2) = |d_K|^(-1/2)`. -/
theorem finiteAdeleSelfDualHaar_eq_smul :
    finiteAdeleSelfDualHaar K = (NNReal.sqrt ‖discr K‖₊)⁻¹ • finiteAdeleHaar K := by
  rw [← finprod_absNorm_pow_count_differentIdeal_rpow, finiteAdeleHaar_eq_restrictedAddHaar]
  exact restrictedAddHaar_eq_finprod_smul _ _ _ _ _ _
    (selfDualMeasure_adicCompletionAddChar_eq_smul_localAddHaar K)

/-- **The finite self-dual mass of `Ô`**: the restricted product of the local self-dual measures
gives the integral finite adeles `Ô = ∏_v 𝒪_v` mass `∏_v N(𝔇_v)^(-1/2) = |d_K|^(-1/2)`. -/
theorem finiteAdeleSelfDualHaar_integralAdeles :
    finiteAdeleSelfDualHaar K (FiniteAdeleRing.integralAdeles (𝓞 K) K) =
      ((NNReal.sqrt ‖discr K‖₊)⁻¹ : ℝ≥0) := by
  simp [finiteAdeleSelfDualHaar_eq_smul]

/-! ### The infinite adeles -/

open scoped Classical in
/-- **`μ_∞` is the product of the archimedean self-dual measures**: transported to the mixed space
`ℝ^{r₁} × ℂ^{r₂}`, it is the product of Lebesgue measure `dx` at the real places, which is
self-dual for `ψ_ℝ` (`Real.fourierIntegral_fourierIntegral_fourierChar`), and of `2 dx dy` at the
complex places, which is self-dual for `ψ_ℂ`
(`TauCeti.fourierIntegral_fourierIntegral_complexTraceChar`). -/
theorem infiniteAdeleHaar_eq_map_pi :
    infiniteAdeleHaar K =
      ((Measure.pi fun _ : {w : InfinitePlace K // w.IsReal} ↦ (volume : Measure ℝ)).prod
        (Measure.pi fun _ : {w : InfinitePlace K // w.IsComplex} ↦
          (2 : ℝ≥0) • (volume : Measure ℂ))).map
        (InfiniteAdeleRing.continuousAddEquivMixedSpace K).symm := by
  have hpi : (Measure.pi fun _ : {w : InfinitePlace K // w.IsComplex} ↦
      (2 : ℝ≥0) • (volume : Measure ℂ)) =
      (2 : ℝ≥0∞) ^ InfinitePlace.nrComplexPlaces K •
        Measure.pi fun _ : {w : InfinitePlace K // w.IsComplex} ↦ (volume : Measure ℂ) := by
    refine Measure.pi_eq (μ := fun _ ↦ (2 : ℝ≥0) • (volume : Measure ℂ)) fun s _ ↦ ?_
    simp [Finset.prod_mul_distrib, Finset.prod_const, InfinitePlace.nrComplexPlaces]
  rw [hpi, Measure.prod_smul_right, Measure.map_smul, infiniteAdeleHaar_def]
  · rfl
  · exact (InfiniteAdeleRing.continuousAddEquivMixedSpace K).symm.continuous.aemeasurable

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

instance isAddHaarMeasure_adeleSelfDualHaar : (adeleSelfDualHaar K).IsAddHaarMeasure :=
  inferInstanceAs <| ((infiniteAdeleHaar K).prod (finiteAdeleSelfDualHaar K)).IsAddHaarMeasure

/-- **The self-dual measure is `|d_K|^(-1/2)` times the normalized Haar measure** `adeleHaar`. -/
theorem adeleSelfDualHaar_eq_smul :
    adeleSelfDualHaar K = (NNReal.sqrt ‖discr K‖₊)⁻¹ • adeleHaar K := by
  rw [adeleSelfDualHaar_def, finiteAdeleSelfDualHaar_eq_smul, ENNReal.smul_def,
    Measure.prod_smul_right, adeleHaar_def, ← ENNReal.smul_def]

open scoped Classical in
/-- `adeleSelfDualHaar` is the product of Lebesgue measure on the mixed space, transported to
`K_∞`, with `2^{r₂} |d_K|^(-1/2) μ_f`; this is the form in which
`measure_adeleFundamentalDomain_eq_one` computes the mass of `F × Ô`. -/
theorem adeleSelfDualHaar_eq_prod_volume :
    adeleSelfDualHaar K =
      ((volume : Measure (mixedEmbedding.mixedSpace K)).map
        (InfiniteAdeleRing.ringEquiv_mixedSpace K).symm).prod
        (((2 : ℝ≥0∞) ^ InfinitePlace.nrComplexPlaces K *
          ((NNReal.sqrt ‖discr K‖₊)⁻¹ : ℝ≥0)) • finiteAdeleHaar K) := by
  have he : ((InfiniteAdeleRing.continuousAddEquivMixedSpace K).symm :
      mixedEmbedding.mixedSpace K → InfiniteAdeleRing K) =
      (InfiniteAdeleRing.ringEquiv_mixedSpace K).symm :=
    funext (InfiniteAdeleRing.continuousAddEquivMixedSpace_symm_apply K)
  rw [adeleSelfDualHaar_def, finiteAdeleSelfDualHaar_eq_smul, infiniteAdeleHaar_def, he,
    ENNReal.smul_def, Measure.prod_smul_left, Measure.prod_smul_right, Measure.prod_smul_right,
    smul_smul]

open scoped Classical in
/-- **`K` has covolume one for the self-dual measure**: the fundamental domain `F × Ô` of `K` in
`𝔸_K` has self-dual measure one. The infinite factor `F` has `μ_∞` mass `|d_K|^(1/2)`, the
covolume of `𝓞_K` (`measure_adeleFundamentalDomain`), and `Ô` has mass `|d_K|^(-1/2)`. -/
theorem adeleSelfDualHaar_adeleFundamentalDomain :
    adeleSelfDualHaar K (adeleFundamentalDomain K) = 1 := by
  rw [adeleSelfDualHaar_eq_prod_volume]
  refine measure_adeleFundamentalDomain_eq_one K _ ?_
  rw [_root_.smul_apply, finiteAdeleHaar_integralAdeles, smul_eq_mul, mul_one, div_eq_mul_inv,
    ENNReal.coe_inv (by simpa using discr_ne_zero K)]

/-- **`𝔸_K / K` has volume one for the self-dual measure**: every null-measurable fundamental
domain of `K` acting on `𝔸_K` by translation has self-dual measure one. -/
theorem _root_.MeasureTheory.IsAddFundamentalDomain.adeleSelfDualHaar_eq_one {s : Set 𝔸[K]}
    (hs : IsAddFundamentalDomain (AdeleRing.principalSubgroup (𝓞 K) K) s (adeleSelfDualHaar K)) :
    adeleSelfDualHaar K s = 1 :=
  have : Countable (AdeleRing.principalSubgroup (𝓞 K) K) :=
    (Set.countable_range (algebraMap K 𝔸[K])).to_subtype
  (hs.measure_eq (isAddFundamentalDomain_adeleFundamentalDomain K _)).trans
    (adeleSelfDualHaar_adeleFundamentalDomain K)

/-- **The self-dual measure is characterized by covolume one**: an additive Haar measure `μ` on
`𝔸_K` is the self-dual measure exactly when the fundamental domain `F × Ô` of `K` has `μ` mass
one. -/
theorem eq_adeleSelfDualHaar_iff (μ : Measure 𝔸[K]) [μ.IsAddHaarMeasure] :
    μ = adeleSelfDualHaar K ↔ μ (adeleFundamentalDomain K) = 1 := by
  refine ⟨fun h ↦ h ▸ adeleSelfDualHaar_adeleFundamentalDomain K, fun h ↦ ?_⟩
  have h1 := adeleSelfDualHaar_adeleFundamentalDomain K
  exact isAddLeftInvariant_eq_of_apply_eq μ (adeleSelfDualHaar K) (h1 ▸ one_ne_zero)
    (h1 ▸ ENNReal.one_ne_top) (h.trans h1.symm)

end TauCeti.GlobalNumberFields
