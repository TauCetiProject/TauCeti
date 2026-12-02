/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.SchwartzBruhat.Pi
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.IdealLattice
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.PoissonSummation.Pi
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.TraceDual
import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.Poisson
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CosetExpansion
import TauCeti.Topology.Algebra.Support

/-!
# Poisson summation on `𝔸_K^ι`

Let `K` be a number field with adeles `𝔸_K = K_∞ × 𝔸_f`, let `ι` be a finite type, and let
`S(𝔸_K^ι)` (`adelePiSchwartzBruhat`) be the Schwartz–Bruhat space of `𝔸_K^ι` with its self-dual
Fourier transform `𝓕 f (y) = ∫ ψ (-∑ᵢ xᵢ yᵢ) f (x) dx` (`adelePiFourier`). This file proves
**Poisson summation** for the lattice `K^ι ⊂ 𝔸_K^ι`: for `f ∈ S(𝔸_K^ι)` both `γ ↦ f γ` and
`γ ↦ 𝓕 f γ` are summable over `K^ι`, hence absolutely summable since `ℂ` is finite-dimensional
(`summable_norm_iff`), and `∑_{γ ∈ K^ι} 𝓕 f (γ) = ∑_{γ ∈ K^ι} f (γ)`
(`tsum_adelePiFourier_algebraMap`).

The archimedean factor of a generator of `S(𝔸_K^ι)` is a Schwartz function on `(ℝ^{r₁} × ℂ^{r₂})^ι`
that need not be a product, so the one-variable formula `tsum_adeleFourier_algebraMap` does not
apply coordinatewise. Instead, both sides are linear in `f`, and a test function on `𝔸_f^ι` is a
finite combination of products `∏ᵢ 1_{yᵢ + Iᵢ Ô} (xᵢ)` of cosets of adelic ideals
(`IsDedekindDomain.FiniteAdeleRing.exists_eq_sum_prod_indicator_finiteAdelicIdeal`), where by
density of `K` in `𝔸_f` the `yᵢ` may be taken in `K`. For the generator `φ ⊗ ∏ᵢ 1_{bᵢ + Iᵢ Ô}` with
`bᵢ ∈ K`, the `K^ι`-points of the support are `b + ∏ᵢ Iᵢ`, so the left side is
`∑_{ℓ ∈ ∏ σ(Iᵢ)} φ (σ b + ℓ)`. The transform is
`mixedPiFourier K ι φ ⊗ ∏ᵢ |d_K|^(-1/2) 𝓕_f 1_{bᵢ + Iᵢ Ô}` (`adelePiFourier_adelePiTensor_prod`),
whose `K^ι`-points are `∏ᵢ Iᵢ^∨`, `Iᵢ^∨ = 𝔇⁻¹ Iᵢ⁻¹`. Poisson
summation over the product lattice `∏ σ(Iᵢ)` of `(ℝ^{r₁} × ℂ^{r₂})^ι`
(`TauCeti.NumberField.mixedEmbedding.tsum_pi_eq_tsum_pi_mixedDual`), whose dual is
`∏ -T σ(Iᵢ^∨)` (`TauCeti.NumberField.mixedEmbedding.mixedDual_idealLattice`), identifies the two.
The constants cancel in each coordinate: `|d_K|^(-1/2) μ_f(Iᵢ Ô) 2^{r₂} covol σ(Iᵢ) = 1`
(`sqrt_abs_discr_mul_inv_covolume_idealLattice`), the factor `2^{r₂}` coming from the measure `μ_∞`.

## Main results

* `TauCeti.GlobalNumberFields.summable_algebraMap_of_mem_adelePiSchwartzBruhat`,
  `TauCeti.GlobalNumberFields.summable_adelePiFourier_algebraMap`: summability over `K^ι`.
* `TauCeti.GlobalNumberFields.tsum_adelePiFourier_algebraMap`: Poisson summation,
  `∑_{γ ∈ K^ι} 𝓕 f (γ) = ∑_{γ ∈ K^ι} f (γ)`.

## References

* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, in J. W. S. Cassels
  and A. Fröhlich, eds., *Algebraic Number Theory* (1967), §4.2.
* A. Weil, *Basic Number Theory*, Chapter VII, §2.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing MeasureTheory NumberField
  NumberField.mixedEmbedding NumberField.InfinitePlace SchwartzMap Set Function
open TauCeti.NumberField.mixedEmbedding
open scoped NumberField.AdeleRing nonZeroDivisors Real NNReal FourierTransform

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]

local notation "𝔸f" => FiniteAdeleRing (𝓞 K) K

local notation "eMixed" => InfiniteAdeleRing.continuousAddEquivMixedSpace K

local notation "𝔇⁻¹" => Units.mk0 (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K))
  (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)

/-! ### The archimedean transform in Euclidean terms -/

open scoped Classical in
/-- The image of `μ_∞` on the mixed space is `2 ^ r₂` times its volume. -/
private theorem map_infiniteAdeleHaar :
    (infiniteAdeleHaar K).map eMixed =
      ((2 : ℝ≥0) ^ nrComplexPlaces K) • (volume : Measure (mixedSpace K)) := by
  have hm : Measurable (eMixed : InfiniteAdeleRing K → mixedSpace K) :=
    (eMixed).continuous.measurable
  have hm' : Measurable ((eMixed).symm : mixedSpace K → InfiniteAdeleRing K) :=
    (eMixed).symm.continuous.measurable
  have he : (volume.map (eMixed).symm).map eMixed = (volume : Measure (mixedSpace K)) := by
    rw [Measure.map_map hm hm', show ⇑eMixed ∘ ⇑(eMixed).symm = id from
      funext (eMixed).apply_symm_apply, Measure.map_id]
  rw [infiniteAdeleHaar_def, Measure.map_smul, he, ENNReal.smul_def, ENNReal.coe_pow,
    ENNReal.coe_ofNat]
  exact hm.aemeasurable

open scoped Classical in
/-- `mixedPiFourier K ι φ v` is `2 ^ (r₂ |ι|)` times the Euclidean transform of `φ` for the volume
of `(ℝ^{r₁} × ℂ^{r₂})^ι`, at `-T v` with `T = traceToEuclidean K`. -/
private theorem mixedPiFourier_eq_mul_integral (φ : 𝓢(ι → mixedSpace K, ℂ))
    (v : ι → mixedSpace K) :
    mixedPiFourier K ι φ v = ((2 : ℂ) ^ nrComplexPlaces K) ^ Fintype.card ι *
      ∫ u, 𝐞 (-∑ i, mixedInner K (u i) (-traceToEuclidean K (v i))) • φ u := by
  rw [mixedPiFourier_apply, map_infiniteAdeleHaar,
    Measure.pi_smul (fun _ ↦ (2 : ℝ≥0) ^ nrComplexPlaces K) (fun _ ↦ volume), ← volume_pi,
    integral_smul_nnreal_measure]
  simp [mixedInner_neg_right, Finset.sum_neg_distrib, NNReal.smul_def, Finset.prod_const,
    Finset.card_univ]

/-! ### Generators -/

open scoped Classical in
/-- The generator `φ ⊗ ∏ᵢ 1_{yᵢ + Iᵢ Ô}` of `S(𝔸_K^ι)`. -/
private def gen (φ : 𝓢(ι → mixedSpace K, ℂ)) (I : ι → (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (y : ι → 𝔸f) : (ι → 𝔸[K]) → ℂ :=
  adelePiTensor K φ fun x ↦ ∏ i, (finiteAdelicIdeal (I i) : Set 𝔸f).indicator 1 (x i - y i)

open scoped Classical in
private theorem gen_mem (φ : 𝓢(ι → mixedSpace K, ℂ)) (I : ι → (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (y : ι → 𝔸f) : gen φ I y ∈ adelePiSchwartzBruhat K ι :=
  adelePiTensor_prod_mem_adelePiSchwartzBruhat φ
    (fun i ↦ OpenAddSubgroup.isLocallyConstant_indicator_sub
      ⟨(finiteAdelicIdeal (I i)).toAddSubgroup, isOpen_finiteAdelicIdeal _⟩ (y i))
    fun i ↦ (Units.isCompact_finiteAdelicIdeal (I i)).hasCompactSupport_indicator_sub 1 (y i)

omit [Field K] [NumberField K] in
/-- A product of indicators is the indicator of the product set. -/
private theorem prod_indicator_one (s : ι → Set K) (x : ι → K) :
    ∏ i, (s i).indicator (1 : K → ℂ) (x i) = (univ.pi s).indicator 1 x := by
  by_cases h : x ∈ univ.pi s
  · rw [indicator_of_mem h]
    exact Finset.prod_eq_one fun i _ ↦ indicator_of_mem (h i (mem_univ i)) _
  · obtain ⟨i, hi⟩ : ∃ i, x i ∉ s i := by simpa [mem_univ_pi] using h
    rw [indicator_of_notMem h, Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)]

omit [Field K] [NumberField K] [Fintype ι] in
/-- The points of `K^ι` lying in `∏ᵢ sᵢ`, coordinatewise. -/
private def piSubtypeEquiv (s : ι → Set K) : univ.pi s ≃ ((i : ι) → s i) :=
  (Equiv.subtypeEquivRight fun _ ↦ mem_univ_pi).trans Equiv.subtypePiEquivPi

omit [Field K] [NumberField K] [Fintype ι] in
private theorem coe_piSubtypeEquiv (s : ι → Set K) (x : univ.pi s) (i : ι) :
    (piSubtypeEquiv s x i : K) = (x : ι → K) i :=
  rfl

omit [Fintype ι] in
open scoped Classical in
/-- `coeIdealLatticeEquiv` on the coordinates of a point of `∏ᵢ Iᵢ`. -/
private theorem coe_coeIdealLatticeEquiv_piSubtypeEquiv (I : ι → (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (x : univ.pi fun i ↦ ((I i : FractionalIdeal (𝓞 K)⁰ K) : Set K)) (i : ι) :
    (coeIdealLatticeEquiv (I i) (piSubtypeEquiv _ x i) : mixedSpace K) =
      mixedEmbedding K ((x : ι → K) i) :=
  coe_coeIdealLatticeEquiv (I i) _

open scoped Classical in
/-- At `γ ∈ K^ι`, the generator `φ ⊗ ∏ᵢ 1_{bᵢ + Iᵢ Ô}` with `b ∈ K^ι` is
`φ (σ γ) ∏ᵢ 1_{Iᵢ} (γᵢ - bᵢ)`. -/
private theorem gen_algebraMap (φ : 𝓢(ι → mixedSpace K, ℂ))
    (I : ι → (FractionalIdeal (𝓞 K)⁰ K)ˣ) (b γ : ι → K) :
    gen φ I (fun i ↦ algebraMap K 𝔸f (b i)) (fun i ↦ algebraMap K 𝔸[K] (γ i)) =
      φ (fun i ↦ mixedEmbedding K (γ i)) *
        ∏ i, ((I i : FractionalIdeal (𝓞 K)⁰ K) : Set K).indicator 1 (γ i - b i) := by
  simp only [gen, adelePiTensor_apply, AdeleRing.continuousAddEquivMixedSpace_algebraMap_fst,
    AdeleRing.algebraMap_snd_def, ← map_sub, indicator_finiteAdelicIdeal_algebraMap]
  rfl

open scoped Classical in
/-- The `K^ι`-sum of the generator `φ ⊗ ∏ᵢ 1_{bᵢ + Iᵢ Ô}`, `b ∈ K^ι`, is the lattice sum
`∑_{ℓ ∈ ∏ σ(Iᵢ)} φ (σ b + ℓ)`. -/
private theorem hasSum_gen_algebraMap (φ : 𝓢(ι → mixedSpace K, ℂ))
    (I : ι → (FractionalIdeal (𝓞 K)⁰ K)ˣ) (b : ι → K) :
    HasSum (fun γ : ι → K ↦
        gen φ I (fun i ↦ algebraMap K 𝔸f (b i)) (fun i ↦ algebraMap K 𝔸[K] (γ i)))
      (∑' ℓ : (i : ι) → idealLattice K (I i),
        φ ((fun i ↦ mixedEmbedding K (b i)) + fun i ↦ (ℓ i : mixedSpace K))) := by
  rw [← (Equiv.addLeft b).hasSum_iff]
  have hfun : (fun γ : ι → K ↦ gen φ I (fun i ↦ algebraMap K 𝔸f (b i))
      (fun i ↦ algebraMap K 𝔸[K] (γ i))) ∘ Equiv.addLeft b =
      (univ.pi fun i ↦ ((I i : FractionalIdeal (𝓞 K)⁰ K) : Set K)).indicator
        (fun x ↦ φ fun i ↦ mixedEmbedding K (b i + x i)) := by
    funext x
    rw [comp_apply, Equiv.coe_addLeft, gen_algebraMap]
    simp only [Pi.add_apply, add_sub_cancel_left]
    rw [prod_indicator_one]
    by_cases h : x ∈ univ.pi fun i ↦ ((I i : FractionalIdeal (𝓞 K)⁰ K) : Set K) <;> simp [h]
  rw [hfun, ← hasSum_subtype_iff_indicator]
  let e := (piSubtypeEquiv _).trans (Equiv.piCongrRight fun i ↦ coeIdealLatticeEquiv (I i))
  convert (e.hasSum_iff (f := fun ℓ : (i : ι) → idealLattice K (I i) ↦
    φ ((fun i ↦ mixedEmbedding K (b i)) + fun i ↦ (ℓ i : mixedSpace K)))).2
    (summable_pi_poisson_left (fun i ↦ idealLattice K (I i)) φ _).hasSum using 1
  funext x
  simp only [comp_apply, e, Equiv.trans_apply, Equiv.piCongrRight_apply, map_add]
  congr 1
  funext i
  simp only [Pi.add_apply, Pi.map_apply]
  rw [coe_coeIdealLatticeEquiv_piSubtypeEquiv]

open scoped Classical in
/-- At `γ ∈ K^ι`, the transform of the generator `φ ⊗ ∏ᵢ 1_{bᵢ + Iᵢ Ô}` with `b ∈ K^ι` is supported
on `∏ᵢ Iᵢ^∨`, where it is `∏ᵢ (|d_K|^(-1/2) μ_f(Iᵢ Ô))` times
`mixedPiFourier K ι φ (σ γ) exp (2πi ∑ᵢ ⟨σ bᵢ, -T (σ γᵢ)⟩)`. -/
private theorem adelePiFourier_gen_algebraMap (φ : 𝓢(ι → mixedSpace K, ℂ))
    (I : ι → (FractionalIdeal (𝓞 K)⁰ K)ˣ) (b γ : ι → K) :
    adelePiFourier K ι (gen φ I fun i ↦ algebraMap K 𝔸f (b i))
        (fun i ↦ algebraMap K 𝔸[K] (γ i)) =
      (univ.pi fun i ↦ (((𝔇⁻¹ * (I i)⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
          FractionalIdeal (𝓞 K)⁰ K) : Set K)).indicator
        (fun γ ↦ (∏ i, (((√|(discr K : ℝ)|)⁻¹ : ℝ) : ℂ) *
            (((finiteAdeleHaar K).real (finiteAdelicIdeal (I i)) : ℝ) : ℂ)) *
          (mixedPiFourier K ι φ (fun i ↦ mixedEmbedding K (γ i)) *
            Complex.exp (2 * π * Complex.I * ∑ i, mixedInner K (mixedEmbedding K (b i))
              (-traceToEuclidean K (mixedEmbedding K (γ i)))))) γ := by
  have hF := adelePiFourier_adelePiTensor_prod (K := K) φ
    fun i z ↦ (finiteAdelicIdeal (I i) : Set 𝔸f).indicator 1 (z - algebraMap K 𝔸f (b i))
  beta_reduce at hF
  rw [gen, hF, adelePiTensor_apply]
  simp only [AdeleRing.continuousAddEquivMixedSpace_algebraMap_fst, AdeleRing.algebraMap_snd_def,
    finiteAdeleFourier_indicator_sub, Circle.smul_def, finiteAdeleAddChar_neg_algebraMap_mul,
    indicator_finiteAdelicIdeal_algebraMap, smul_eq_mul]
  by_cases h : γ ∈ univ.pi fun i ↦ (((𝔇⁻¹ * (I i)⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
      FractionalIdeal (𝓞 K)⁰ K) : Set K)
  · rw [indicator_of_mem h, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
    simp only [indicator_of_mem (h _ (mem_univ _)), Finset.prod_mul_distrib]
    ring
  · obtain ⟨i, hi⟩ : ∃ i, γ i ∉ (((𝔇⁻¹ * (I i)⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
        FractionalIdeal (𝓞 K)⁰ K) : Set K) := by simpa [mem_univ_pi] using h
    rw [indicator_of_notMem h, Finset.prod_eq_zero (Finset.mem_univ i)
      (by rw [indicator_of_notMem hi, mul_zero, mul_zero]), mul_zero]

open scoped Classical in
/-- The points of `K^ι` in `∏ᵢ Iᵢ^∨` are, through `γ ↦ -T (σ γ)`, the dual lattice of `∏ᵢ σ(Iᵢ)`. -/
private def dualEquiv (I : ι → (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    univ.pi (fun i ↦ (((𝔇⁻¹ * (I i)⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
      FractionalIdeal (𝓞 K)⁰ K) : Set K)) ≃ ((i : ι) → mixedDual K (idealLattice K (I i))) :=
  (piSubtypeEquiv _).trans (Equiv.piCongrRight fun i ↦ (coeIdealLatticeEquiv _).trans
    ((idealLatticeEquivMixedDual (coe_mk0_dual_one_mul_inv (I i))).trans (Equiv.neg _)))

omit [Fintype ι] in
open scoped Classical in
private theorem coe_dualEquiv_apply (I : ι → (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (x : univ.pi (fun i ↦ (((𝔇⁻¹ * (I i)⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
      FractionalIdeal (𝓞 K)⁰ K) : Set K))) (i : ι) :
    (dualEquiv I x i : mixedSpace K) = -traceToEuclidean K (mixedEmbedding K ((x : ι → K) i)) := by
  simp only [dualEquiv, Equiv.trans_apply, Equiv.piCongrRight_apply, Pi.map_apply,
    Equiv.neg_apply, NegMemClass.coe_neg, coe_idealLatticeEquivMixedDual]
  rw [coe_coeIdealLatticeEquiv_piSubtypeEquiv (fun i ↦ 𝔇⁻¹ * (I i)⁻¹)]

open scoped Classical in
/-- The constants of Poisson summation cancel:
`∏ᵢ (|d_K|^(-1/2) μ_f(Iᵢ Ô)) 2^{r₂ |ι|} ∏ᵢ covol σ(Iᵢ) = 1`. -/
private theorem prod_mul_covolume_idealLattice (I : ι → (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    (∏ i, (((√|(discr K : ℝ)|)⁻¹ : ℝ) : ℂ) *
        (((finiteAdeleHaar K).real (finiteAdelicIdeal (I i)) : ℝ) : ℂ)) *
      ((2 : ℂ) ^ nrComplexPlaces K) ^ Fintype.card ι *
        ∏ i, (ZLattice.covolume (idealLattice K (I i)) : ℂ) = 1 := by
  rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  have hs : (√|(discr K : ℝ)| : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2
    (Real.sqrt_pos.2 (abs_pos.2 (Int.cast_ne_zero.2 (discr_ne_zero K)))).ne'
  have hc : (ZLattice.covolume (idealLattice K (I i)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (ZLattice.covolume_ne_zero _ _)
  have h2 : (2 : ℂ) ^ nrComplexPlaces K ≠ 0 := pow_ne_zero _ two_ne_zero
  have h := sqrt_abs_discr_mul_inv_covolume_idealLattice (I i)
  have hμ : (((finiteAdeleHaar K).real (finiteAdelicIdeal (I i)) : ℝ) : ℂ) =
      √|(discr K : ℝ)| * (ZLattice.covolume (idealLattice K (I i)) : ℂ)⁻¹ /
        2 ^ nrComplexPlaces K := by
    rw [h]
    field_simp
  rw [hμ]
  push_cast
  field_simp

open scoped Classical in
/-- The `K^ι`-sum of the transform of `φ ⊗ ∏ᵢ 1_{bᵢ + Iᵢ Ô}`, `b ∈ K^ι`, is the lattice sum
`∑_{ℓ ∈ ∏ σ(Iᵢ)} φ (σ b + ℓ)`, by Poisson summation over `∏ σ(Iᵢ)`. -/
private theorem hasSum_adelePiFourier_gen_algebraMap (φ : 𝓢(ι → mixedSpace K, ℂ))
    (I : ι → (FractionalIdeal (𝓞 K)⁰ K)ˣ) (b : ι → K) :
    HasSum (fun γ : ι → K ↦ adelePiFourier K ι (gen φ I fun i ↦ algebraMap K 𝔸f (b i))
        (fun i ↦ algebraMap K 𝔸[K] (γ i)))
      (∑' ℓ : (i : ι) → idealLattice K (I i),
        φ ((fun i ↦ mixedEmbedding K (b i)) + fun i ↦ (ℓ i : mixedSpace K))) := by
  simp only [adelePiFourier_gen_algebraMap]
  rw [← hasSum_subtype_iff_indicator]
  have h := (summable_pi_poisson_right (fun i ↦ idealLattice K (I i)) φ
    (fun i ↦ mixedEmbedding K (b i))).hasSum.mul_left
      ((∏ i, (((√|(discr K : ℝ)|)⁻¹ : ℝ) : ℂ) *
        (((finiteAdeleHaar K).real (finiteAdelicIdeal (I i)) : ℝ) : ℂ)) *
      ((2 : ℂ) ^ nrComplexPlaces K) ^ Fintype.card ι)
  rw [← (dualEquiv I).hasSum_iff] at h
  convert h using 1
  · funext x
    simp only [comp_apply, coe_dualEquiv_apply, mixedPiFourier_eq_mul_integral]
    ring
  · rw [tsum_pi_eq_tsum_pi_mixedDual,
      ← eq_inv_of_mul_eq_one_left (prod_mul_covolume_idealLattice (K := K) I)]

/-! ### Poisson summation on `S(𝔸_K^ι)` -/

variable (K ι) in
/-- `f` satisfies Poisson summation over `K^ι`: `f` and `𝓕 f` sum over `K^ι` to the same value. -/
private def IsPoissonPair (f : (ι → 𝔸[K]) → ℂ) : Prop :=
  ∃ S : ℂ, HasSum (fun γ : ι → K ↦ f fun i ↦ algebraMap K 𝔸[K] (γ i)) S ∧
    HasSum (fun γ : ι → K ↦ adelePiFourier K ι f fun i ↦ algebraMap K 𝔸[K] (γ i)) S

private theorem isPoissonPair_zero : IsPoissonPair K ι 0 :=
  ⟨0, by simp, by simp⟩

private theorem IsPoissonPair.add {f g : (ι → 𝔸[K]) → ℂ} (hf : f ∈ adelePiSchwartzBruhat K ι)
    (hg : g ∈ adelePiSchwartzBruhat K ι) (hPf : IsPoissonPair K ι f)
    (hPg : IsPoissonPair K ι g) : IsPoissonPair K ι (f + g) := by
  obtain ⟨S, h1, h2⟩ := hPf
  obtain ⟨T, h3, h4⟩ := hPg
  refine ⟨S + T, h1.add h3, ?_⟩
  rw [adelePiFourier_add (integrable_of_mem_adelePiSchwartzBruhat hf)
    (integrable_of_mem_adelePiSchwartzBruhat hg)]
  exact h2.add h4

private theorem IsPoissonPair.smul (c : ℂ) {f : (ι → 𝔸[K]) → ℂ} (hPf : IsPoissonPair K ι f) :
    IsPoissonPair K ι (c • f) := by
  obtain ⟨S, h1, h2⟩ := hPf
  refine ⟨c * S, h1.mul_left c, ?_⟩
  rw [adelePiFourier_smul]
  exact h2.mul_left c

open scoped Classical in
/-- Poisson summation for a generator `φ ⊗ ∏ᵢ 1_{yᵢ + Iᵢ Ô}` with `y` any point of `𝔸_f^ι`: since
`K` is dense in `𝔸_f`, the coset `yᵢ + Iᵢ Ô` is `bᵢ + Iᵢ Ô` for some `bᵢ ∈ K`. -/
private theorem isPoissonPair_gen (φ : 𝓢(ι → mixedSpace K, ℂ))
    (I : ι → (FractionalIdeal (𝓞 K)⁰ K)ˣ) (y : ι → 𝔸f) : IsPoissonPair K ι (gen φ I y) := by
  choose b hb using fun i ↦ (denseRange_algebraMap (𝓞 K) K).exists_mem_open
    ((isOpen_finiteAdelicIdeal (I i)).preimage (continuous_sub_right (y i))) ⟨y i, by simp⟩
  have heq : gen φ I y = gen φ I fun i ↦ algebraMap K 𝔸f (b i) := by
    funext x
    simp only [gen, adelePiTensor_apply]
    congr 1
    exact Finset.prod_congr rfl fun i _ ↦ (indicator_finiteAdelicIdeal_sub_congr (I i) (hb i) _)
  rw [heq]
  exact ⟨_, hasSum_gen_algebraMap φ I b, hasSum_adelePiFourier_gen_algebraMap φ I b⟩

open scoped Classical in
/-- Poisson summation holds on `S(𝔸_K^ι)`: a test function on `𝔸_f^ι` is a finite combination of
the products `∏ᵢ 1_{yᵢ + Iᵢ Ô}`. -/
private theorem isPoissonPair_of_mem {f : (ι → 𝔸[K]) → ℂ} (hf : f ∈ adelePiSchwartzBruhat K ι) :
    IsPoissonPair K ι f := by
  induction hf using adelePiSchwartzBruhat_induction with
  | tensor φ g hg hgc =>
    choose t s hs using fun i ↦ exists_eq_sum_indicator_finiteAdelicIdeal (hg i) (hgc i)
    have heq : (adelePiTensor K φ fun x ↦ ∏ i, g i (x i)) =
        ∑ y ∈ Fintype.piFinset s,
          (∏ i, g i (y i)) • gen φ (fun i ↦ toFractionalIdeal (t i)) y := by
      funext x
      rw [adelePiTensor_apply, Finset.prod_congr rfl fun i _ ↦ hs i (x i).2, Finset.prod_univ_sum,
        Finset.mul_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hfac (i : ι) : (finiteAdelicIdeal (toFractionalIdeal (t i)) : Set 𝔸f).indicator
          (fun _ ↦ g i (y i)) ((x i).2 - y i) = g i (y i) *
            (finiteAdelicIdeal (toFractionalIdeal (t i)) : Set 𝔸f).indicator 1 ((x i).2 - y i) := by
        simp only [indicator_apply, Pi.one_apply]
        split_ifs <;> simp
      rw [Finset.prod_congr rfl fun i _ ↦ hfac i, Finset.prod_mul_distrib]
      simp only [Pi.smul_apply, gen, adelePiTensor_apply, smul_eq_mul]
      ring
    rw [heq]
    refine (Finset.sum_induction _
      (fun f ↦ f ∈ adelePiSchwartzBruhat K ι ∧ IsPoissonPair K ι f)
      (fun f g hf hg ↦ ⟨add_mem hf.1 hg.1, hf.2.add hf.1 hg.1 hg.2⟩)
      ⟨zero_mem _, isPoissonPair_zero⟩ fun y _ ↦
        ⟨Submodule.smul_mem _ _ (gen_mem _ _ _), (isPoissonPair_gen _ _ _).smul _⟩).2
  | zero => exact isPoissonPair_zero
  | add f g hf hg hPf hPg => exact hPf.add hf hg hPg
  | smul c f _ hPf => exact hPf.smul c

/-- **Schwartz–Bruhat functions on `𝔸_K^ι` are summable over `K^ι`.** Since `ℂ` is
finite-dimensional, the sum converges absolutely (`summable_norm_iff`). -/
theorem summable_algebraMap_of_mem_adelePiSchwartzBruhat {f : (ι → 𝔸[K]) → ℂ}
    (hf : f ∈ adelePiSchwartzBruhat K ι) :
    Summable fun γ : ι → K ↦ f fun i ↦ algebraMap K 𝔸[K] (γ i) :=
  (isPoissonPair_of_mem hf).choose_spec.1.summable

/-- **The transform of a Schwartz–Bruhat function on `𝔸_K^ι` is summable over `K^ι`.** -/
theorem summable_adelePiFourier_algebraMap {f : (ι → 𝔸[K]) → ℂ}
    (hf : f ∈ adelePiSchwartzBruhat K ι) :
    Summable fun γ : ι → K ↦ adelePiFourier K ι f fun i ↦ algebraMap K 𝔸[K] (γ i) :=
  (isPoissonPair_of_mem hf).choose_spec.2.summable

/-- **Poisson summation on `𝔸_K^ι`**, as a `HasSum`: for `f ∈ S(𝔸_K^ι)`, the self-dual transform
`𝓕 f` sums over `K^ι` to `∑_{γ ∈ K^ι} f (γ)`. -/
theorem hasSum_adelePiFourier_algebraMap {f : (ι → 𝔸[K]) → ℂ}
    (hf : f ∈ adelePiSchwartzBruhat K ι) :
    HasSum (fun γ : ι → K ↦ adelePiFourier K ι f fun i ↦ algebraMap K 𝔸[K] (γ i))
      (∑' γ : ι → K, f fun i ↦ algebraMap K 𝔸[K] (γ i)) := by
  obtain ⟨S, h1, h2⟩ := isPoissonPair_of_mem hf
  rwa [h1.tsum_eq]

/-- **Poisson summation on `𝔸_K^ι`.** For a Schwartz–Bruhat function `f` on `𝔸_K^ι` and its
transform `𝓕 f (y) = ∫ ψ (-∑ᵢ xᵢ yᵢ) f (x) dx` for the standard character and the self-dual
measure, `∑_{γ ∈ K^ι} 𝓕 f (γ) = ∑_{γ ∈ K^ι} f (γ)`; both series converge absolutely
(`summable_algebraMap_of_mem_adelePiSchwartzBruhat`, `summable_adelePiFourier_algebraMap`). -/
theorem tsum_adelePiFourier_algebraMap {f : (ι → 𝔸[K]) → ℂ}
    (hf : f ∈ adelePiSchwartzBruhat K ι) :
    ∑' γ : ι → K, adelePiFourier K ι f (fun i ↦ algebraMap K 𝔸[K] (γ i)) =
      ∑' γ : ι → K, f fun i ↦ algebraMap K 𝔸[K] (γ i) :=
  (hasSum_adelePiFourier_algebraMap hf).tsum_eq

end TauCeti.GlobalNumberFields
