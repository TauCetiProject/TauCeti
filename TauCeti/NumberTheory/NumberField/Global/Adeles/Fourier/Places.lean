/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Haar.RestrictedProduct.Pi
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.Finite.Places
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.SchwartzBruhat.Pi
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.Analysis.Complex.Circle.BigOperators
import TauCeti.NumberTheory.NumberField.Discriminant.Basic

/-!
# The adelic Fourier transform of a product over all places

Let `K` be a number field with adeles `𝔸_K = K_∞ × 𝔸_f`. For a Schwartz function `φ` on the
mixed space `K_∞ ≅ ℝ^{r₁} × ℂ^{r₂}` and local functions `f_v : K_v → ℂ` at the finite places with
`f_v = 1_{𝒪_v}` for all but finitely many `v`, consider the function
`φ ⊗ ∏ᶠ v, f_v : x ↦ φ (x_∞) ∏ᶠ v, f_v (x_v)` on `𝔸_K`.

The Fourier transform on `𝔸_K` for the standard character and the self-dual measure
(`adeleSelfDualFourier`) of this function is `𝓕_∞ φ ⊗ ∏ᶠ v, 𝓕_v f_v`
(`adeleSelfDualFourier_adeleTensor_finprod`), where `𝓕_∞ = mixedSchwartzFourier K` is the
transform on `K_∞` for its self-dual measure and `𝓕_v = adicCompletionSelfDualFourier K v` is the
transform on `K_v` for the standard character `ψ_v` and its self-dual measure. So the self-dual
transform acts place by place, with no constant. For the normalized transform `adeleFourier`
(measure `adeleHaar`) the finite factor carries the constant `|d_K|^(1/2)`
(`adeleFourier_adeleTensor_finprod`). No integrability hypothesis on the `f_v` is needed.

The right side is again a function of the same shape: `𝓕_v f_v = 1_{𝒪_v}` for all but finitely
many `v` (`eventually_adicCompletionSelfDualFourier_eq_indicator`).

The same holds on `𝔸_K^ι` for a finite type `ι`. At a finite place `v`, the transform on `K_v^ι`
for `ψ_v`, the dot product and the product of the self-dual measures of `ψ_v` is
`adicCompletionPiSelfDualFourier K ι v`; it takes `x ↦ ∏ᵢ gᵢ (xᵢ)` to `y ↦ ∏ᵢ 𝓕_v gᵢ (yᵢ)`
(`adicCompletionPiSelfDualFourier_prod`), so it fixes `1_{𝒪_v^ι}` at every place not dividing the
different (`adicCompletionPiSelfDualFourier_indicator_pi`). The swap of coordinates
`𝔸_f^ι ≃ Πʳ v, [K_v^ι, 𝒪_v^ι]` carries the product of the finite self-dual measures to the
restricted product of the local product measures
(`measurePreserving_addPiRestrictedProductContinuousAddEquiv_finiteAdeleSelfDualHaar`). So for
`f_v : K_v^ι → ℂ` with `f_v = 1_{𝒪_v^ι}` for all but finitely many `v`, the transform on `𝔸_f^ι` of
`x ↦ ∏ᶠ v, f_v (x_v)` is `y ↦ ∏ᶠ v, 𝓕_v f_v (y_v)`
(`fourierIntegral_pi_finiteAdeleSelfDualHaar_finprod`), and the self-dual transform
`adelePiFourier` on `𝔸_K^ι` takes `φ ⊗ ∏ᶠ v, f_v` to `mixedPiFourier K ι φ ⊗ ∏ᶠ v, 𝓕_v f_v`
(`adelePiFourier_adelePiTensor_finprod`).

## Main definitions

* `TauCeti.GlobalNumberFields.adicCompletionPiSelfDualFourier`: the self-dual transform on
  `K_v^ι` for the dot product.

## Main results

* `TauCeti.GlobalNumberFields.adeleSelfDualFourier_adeleTensor_finprod`:
  `𝓕_sd (φ ⊗ ∏ᶠ v, f_v) = 𝓕_∞ φ ⊗ ∏ᶠ v, 𝓕_v f_v`.
* `TauCeti.GlobalNumberFields.adeleFourier_adeleTensor_finprod`: the same for the normalized
  transform, with the factor `|d_K|^(1/2)`.
* `measurePreserving_addPiRestrictedProductContinuousAddEquiv_finiteAdeleSelfDualHaar`: the
  product of the finite self-dual measures on `𝔸_f^ι` is the restricted product of the local
  product measures on `K_v^ι`.
* `TauCeti.GlobalNumberFields.fourierIntegral_pi_finiteAdeleSelfDualHaar_finprod`: the transform on
  `𝔸_f^ι` of `∏ᶠ v, f_v` is `∏ᶠ v, 𝓕_v f_v`.
* `TauCeti.GlobalNumberFields.adelePiFourier_adelePiTensor_finprod`: the same on `𝔸_K^ι`.

## References

* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, in J. W. S. Cassels and
  A. Fröhlich, eds., *Algebraic Number Theory* (1967), §4.1.
* A. Weil, *Basic Number Theory*, Chapter II, §3, Chapter IV, §1 and Chapter VII, §2.
-/

public section

noncomputable section

open Filter IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
  NumberField.mixedEmbedding SchwartzMap

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]

open scoped Classical in
/-- **The normalized adelic transform of a product over all places.** Let `φ` be a Schwartz function
on the mixed space and let `f_v : K_v → ℂ` with `f_v = 1_{𝒪_v}` for all but finitely many finite
places `v`. The transform `adeleFourier` of `φ ⊗ ∏ᶠ v, f_v` is
`𝓕_∞ φ ⊗ |d_K|^(1/2) ∏ᶠ v, 𝓕_v f_v`, where `𝓕_∞ = mixedSchwartzFourier K` and `𝓕_v` is the
self-dual transform at `v`. -/
theorem adeleFourier_adeleTensor_finprod (φ : 𝓢(mixedSpace K, ℂ))
    {f : ∀ v : HeightOneSpectrum (𝓞 K), v.adicCompletion K → ℂ}
    (hf : ∀ᶠ v in cofinite, f v = (v.adicCompletionIntegers K : Set _).indicator 1) :
    adeleFourier K (adeleTensor K φ fun x ↦ ∏ᶠ v, f v (x v)) =
      adeleTensor K (mixedSchwartzFourier K φ) fun y ↦
        √|(discr K : ℝ)| * ∏ᶠ v, adicCompletionSelfDualFourier K v (f v) (y v) := by
  rw [adeleFourier_adeleTensor]
  exact congrArg _ (funext (finiteAdeleFourier_finprod hf))

open scoped Classical in
/-- **The self-dual adelic transform of a product over all places is the product of the local
transforms.** Let `φ` be a Schwartz function on the mixed space and let `f_v : K_v → ℂ` with
`f_v = 1_{𝒪_v}` for all but finitely many finite places `v`. The self-dual transform of
`φ ⊗ ∏ᶠ v, f_v` is `𝓕_∞ φ ⊗ ∏ᶠ v, 𝓕_v f_v`, where `𝓕_∞ = mixedSchwartzFourier K` and `𝓕_v` is the
self-dual transform at `v`. -/
theorem adeleSelfDualFourier_adeleTensor_finprod (φ : 𝓢(mixedSpace K, ℂ))
    {f : ∀ v : HeightOneSpectrum (𝓞 K), v.adicCompletion K → ℂ}
    (hf : ∀ᶠ v in cofinite, f v = (v.adicCompletionIntegers K : Set _).indicator 1) :
    adeleSelfDualFourier K (adeleTensor K φ fun x ↦ ∏ᶠ v, f v (x v)) =
      adeleTensor K (mixedSchwartzFourier K φ) fun y ↦
        ∏ᶠ v, adicCompletionSelfDualFourier K v (f v) (y v) := by
  have hs : (√|(discr K : ℝ)| : ℂ) ≠ 0 := by exact_mod_cast (sqrt_abs_cast_discr_pos K).ne'
  rw [adeleSelfDualFourier_eq_smul, adeleFourier_adeleTensor_finprod φ hf]
  ext y
  rw [Pi.smul_apply, adeleTensor_apply, adeleTensor_apply, Complex.real_smul,
    Complex.ofReal_inv]
  field_simp

/-! ## Products over the places on `𝔸_K^ι` -/

section Pi

open MeasureTheory Module Set Function
open scoped nonZeroDivisors

variable {ι : Type*} [Fintype ι]

local notation "𝔸f" => FiniteAdeleRing (𝓞 K) K

/-! ### The local transforms on `K_v^ι` -/

variable (K ι) in
/-- **The self-dual Fourier transform on `K_v^ι` at a finite place**:
`𝓕_v f (y) = ∫ ψ_v (-∑ᵢ xᵢ yᵢ) f (x) dx` for the standard character `ψ_v` and the product `dx` of
its self-dual measures `N(𝔇_v)^(-1/2) dx_v` over the coordinates. -/
def adicCompletionPiSelfDualFourier (v : HeightOneSpectrum (𝓞 K))
    (f : (ι → v.adicCompletion K) → ℂ) : (ι → v.adicCompletion K) → ℂ :=
  VectorFourier.fourierIntegral (adicCompletionAddChar K v)
    (Measure.pi fun _ : ι ↦ (adicCompletionAddChar K v).selfDualMeasure)
    (dotProductBilin (v.adicCompletion K) (v.adicCompletion K)) f

theorem adicCompletionPiSelfDualFourier_apply (v : HeightOneSpectrum (𝓞 K))
    (f : (ι → v.adicCompletion K) → ℂ) (y : ι → v.adicCompletion K) :
    adicCompletionPiSelfDualFourier K ι v f y =
      ∫ x, adicCompletionAddChar K v (-∑ i, x i * y i) • f x
        ∂Measure.pi fun _ : ι ↦ (adicCompletionAddChar K v).selfDualMeasure := by
  simp only [adicCompletionPiSelfDualFourier, VectorFourier.fourierIntegral,
    dotProductBilin_apply_apply, dotProduct]

theorem adicCompletionPiSelfDualFourier_eq_fourierIntegral (v : HeightOneSpectrum (𝓞 K))
    (f : (ι → v.adicCompletion K) → ℂ) :
    adicCompletionPiSelfDualFourier K ι v f =
      VectorFourier.fourierIntegral (adicCompletionAddChar K v)
        (Measure.pi fun _ : ι ↦ (adicCompletionAddChar K v).selfDualMeasure)
        (dotProductBilin (v.adicCompletion K) (v.adicCompletion K)) f :=
  (rfl)

/-- **The local transform on `K_v^ι` of a product over the coordinates**: the self-dual transform
on `K_v^ι` of `x ↦ ∏ᵢ gᵢ (xᵢ)` is `y ↦ ∏ᵢ 𝓕_v gᵢ (yᵢ)`, where `𝓕_v` is the self-dual transform on
`K_v`. -/
theorem adicCompletionPiSelfDualFourier_prod (v : HeightOneSpectrum (𝓞 K))
    (g : ι → v.adicCompletion K → ℂ) :
    adicCompletionPiSelfDualFourier K ι v (fun x ↦ ∏ i, g i (x i)) =
      fun y ↦ ∏ i, adicCompletionSelfDualFourier K v (g i) (y i) := by
  funext y
  -- the integrand is a product over the coordinates
  have hint (x : ι → v.adicCompletion K) :
      adicCompletionAddChar K v (-∑ i, x i * y i) • ∏ i, g i (x i) =
        ∏ i, adicCompletionAddChar K v (-(x i * y i)) • g i (x i) := by
    simp only [← Finset.sum_neg_distrib, AddChar.map_sum_eq_prod, Circle.smul_def,
      Circle.coe_prod, smul_eq_mul, Finset.prod_mul_distrib]
  rw [adicCompletionPiSelfDualFourier_apply]
  simp_rw [hint]
  rw [integral_fintype_prod_eq_prod fun i t ↦ adicCompletionAddChar K v (-(t * y i)) • g i t]
  simp only [adicCompletionSelfDualFourier_apply]

/-- **The local transform on `K_v^ι` fixes `1_{𝒪_v^ι}` away from the different**: if `v` does not
divide the different of `K`, the self-dual transform on `K_v^ι` of the indicator of `𝒪_v^ι` is
itself. -/
theorem adicCompletionPiSelfDualFourier_indicator_pi {v : HeightOneSpectrum (𝓞 K)}
    (hv : FractionalIdeal.count K v (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K) = 0) :
    adicCompletionPiSelfDualFourier K ι v
        ((univ.pi fun _ ↦ (v.adicCompletionIntegers K : Set (v.adicCompletion K))).indicator 1) =
      (univ.pi fun _ ↦ (v.adicCompletionIntegers K : Set (v.adicCompletion K))).indicator 1 := by
  have hpi : (univ.pi fun _ ↦ (v.adicCompletionIntegers K : Set (v.adicCompletion K))).indicator
      (1 : (ι → v.adicCompletion K) → ℂ) =
        fun x ↦ ∏ i, (v.adicCompletionIntegers K : Set (v.adicCompletion K)).indicator 1 (x i) :=
    funext fun x ↦ by rw [← Finset.coe_univ, indicator_pi_one_apply]
  rw [hpi, adicCompletionPiSelfDualFourier_prod]
  simp only [adicCompletionSelfDualFourier_indicator_adicCompletionIntegers hv]

variable (K ι) in
/-- The self-dual transform on `K_v^ι` fixes `1_{𝒪_v^ι}` for all but finitely many places `v`. -/
theorem eventually_adicCompletionPiSelfDualFourier_indicator_pi :
    ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite,
      adicCompletionPiSelfDualFourier K ι v
          ((univ.pi fun _ ↦ (v.adicCompletionIntegers K : Set (v.adicCompletion K))).indicator 1) =
        (univ.pi fun _ ↦ (v.adicCompletionIntegers K : Set (v.adicCompletion K))).indicator 1 :=
  (FractionalIdeal.finite_factors
    (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K)).mono fun _ hv ↦
      adicCompletionPiSelfDualFourier_indicator_pi hv

/-- If `f_v = 1_{𝒪_v^ι}` for all but finitely many places `v`, then so is its self-dual transform
`𝓕_v f_v` on `K_v^ι`. -/
theorem eventually_adicCompletionPiSelfDualFourier_eq_indicator
    {f : ∀ v : HeightOneSpectrum (𝓞 K), (ι → v.adicCompletion K) → ℂ}
    (hf : ∀ᶠ v in cofinite,
      f v = (univ.pi fun _ ↦ (v.adicCompletionIntegers K : Set (v.adicCompletion K))).indicator 1) :
    ∀ᶠ v in cofinite, adicCompletionPiSelfDualFourier K ι v (f v) =
      (univ.pi fun _ ↦ (v.adicCompletionIntegers K : Set (v.adicCompletion K))).indicator 1 := by
  filter_upwards [hf, eventually_adicCompletionPiSelfDualFourier_indicator_pi K ι]
    with v hv hv'
  rw [hv, hv']

/-! ### The finite adeles -/

variable (K ι) in
/-- **The product of the finite self-dual measures over the places.** The swap of coordinates
`𝔸_f^ι ≃ Πʳ v, [K_v^ι, 𝒪_v^ι]` carries the product of `ι` copies of the finite self-dual measure to
the restricted product of the local product measures `Measure.pi fun _ ↦ dx_v`, where `dx_v` is the
self-dual measure of `ψ_v`. -/
theorem measurePreserving_addPiRestrictedProductContinuousAddEquiv_finiteAdeleSelfDualHaar :
    MeasurePreserving
      (addPiRestrictedProductContinuousAddEquiv (n := ι)
        (fun _ (v : HeightOneSpectrum (𝓞 K)) ↦ v.adicCompletionIntegers K) fun _ ↦ Fact.out)
      (Measure.pi fun _ : ι ↦ finiteAdeleSelfDualHaar K)
      (restrictedAddHaar
        (fun v : HeightOneSpectrum (𝓞 K) ↦
          AddSubgroup.pi univ fun _ : ι ↦ AddSubgroup.ofClass (v.adicCompletionIntegers K))
        (fun v ↦ Measure.pi fun _ : ι ↦ (adicCompletionAddChar K v).selfDualMeasure)
        (eventually_pi_addSubgroupPi_eq_one _ _
          (eventually_selfDualMeasure_adicCompletionAddChar_adicCompletionIntegers K))) := by
  rw [finiteAdeleSelfDualHaar_def]
  exact measurePreserving_addPiRestrictedProductContinuousAddEquiv _ _ _

/-- **Integral of a product over the places on `𝔸_f^ι`.** If `f_v = 1_{𝒪_v^ι}` for all but finitely
many places `v`, the integral of `x ↦ ∏ᶠ v, f_v (x_v)` over `𝔸_f^ι` for the product of the finite
self-dual measures is the product over the places of the integrals of `f_v` for the product of the
self-dual measures of `ψ_v`. -/
theorem integral_pi_finiteAdeleSelfDualHaar_finprod {𝕜 : Type*} [RCLike 𝕜]
    {f : ∀ v : HeightOneSpectrum (𝓞 K), (ι → v.adicCompletion K) → 𝕜}
    (hf : ∀ᶠ v in cofinite,
      f v = (univ.pi fun _ ↦ (v.adicCompletionIntegers K : Set (v.adicCompletion K))).indicator 1) :
    ∫ x, ∏ᶠ v, f v (fun i ↦ x i v) ∂Measure.pi (fun _ : ι ↦ finiteAdeleSelfDualHaar K) =
      ∏ᶠ v, ∫ t, f v t ∂Measure.pi fun _ : ι ↦ (adicCompletionAddChar K v).selfDualMeasure := by
  rw [finiteAdeleSelfDualHaar_def]
  exact integral_pi_restrictedAddHaar_finprod _ _ _ hf

/-- **The transform on `𝔸_f^ι` of a product over the places is the product of the local
transforms.** Let `f_v : K_v^ι → ℂ` with `f_v = 1_{𝒪_v^ι}` for all but finitely many places `v`.
The transform on `𝔸_f^ι` of `x ↦ ∏ᶠ v, f_v (x_v)`, for the standard character `ψ_f`, the dot
product and the product of the finite self-dual measures, is `y ↦ ∏ᶠ v, 𝓕_v f_v (y_v)`. -/
theorem fourierIntegral_pi_finiteAdeleSelfDualHaar_finprod
    {f : ∀ v : HeightOneSpectrum (𝓞 K), (ι → v.adicCompletion K) → ℂ}
    (hf : ∀ᶠ v in cofinite,
      f v = (univ.pi fun _ ↦ (v.adicCompletionIntegers K : Set (v.adicCompletion K))).indicator 1)
    (y : ι → 𝔸f) :
    VectorFourier.fourierIntegral (finiteAdeleAddChar K)
        (Measure.pi fun _ : ι ↦ finiteAdeleSelfDualHaar K) (dotProductBilin 𝔸f 𝔸f)
        (fun x ↦ ∏ᶠ v, f v fun i ↦ x i v) y =
      ∏ᶠ v, adicCompletionPiSelfDualFourier K ι v (f v) fun i ↦ y i v := by
  -- the coordinate at `v` of `-∑ᵢ xᵢ yᵢ` is `-∑ᵢ xᵢ,v yᵢ,v`
  have hev (x : ι → 𝔸f) (v : HeightOneSpectrum (𝓞 K)) :
      (-∑ i, x i * y i) v = -∑ i, x i v * y i v := by
    let e : 𝔸f →+* v.adicCompletion K :=
      RestrictedProduct.evalRingHom (fun v : HeightOneSpectrum (𝓞 K) ↦ v.adicCompletion K)
        (B := fun v ↦ v.adicCompletionIntegers K) (𝓕 := cofinite) v
    have he (a : 𝔸f) : e a = a v := RestrictedProduct.evalRingHom_apply _ a v
    simp only [← he, map_neg, map_sum, map_mul]
  -- for all but finitely many `v`, every `yᵢ,v` is integral
  have hy : ∀ᶠ v in cofinite, ∀ i, y i v ∈ v.adicCompletionIntegers K :=
    eventually_all.2 fun i ↦ (y i).cofinite_mem_adicCompletionIntegers
  -- off finitely many places the local integrand `ψ_v (-∑ᵢ tᵢ yᵢ,v) f_v (t)` is `1_{𝒪_v^ι} (t)`
  have hg : ∀ᶠ v in cofinite, (fun t ↦ adicCompletionAddChar K v (-∑ i, t i * y i v) • f v t) =
      (univ.pi fun _ ↦ (v.adicCompletionIntegers K : Set (v.adicCompletion K))).indicator 1 := by
    filter_upwards [hf, hy] with v hv hyv
    funext t
    by_cases ht : t ∈ univ.pi fun _ ↦ (v.adicCompletionIntegers K : Set (v.adicCompletion K))
    · rw [hv, indicator_of_mem ht, adicCompletionAddChar_apply_of_mem
        (neg_mem (sum_mem fun i _ ↦ mul_mem (ht i (mem_univ i)) (hyv i))), one_smul]
    · rw [hv, indicator_of_notMem ht, smul_zero]
  -- the factors `f_v (x_v)` are `1` for all but finitely many `v`
  have hfx (x : ι → 𝔸f) : HasFiniteMulSupport fun v ↦ f v fun i ↦ x i v :=
    hasFiniteMulSupport_iff_eventually_eq_one.2 <|
      (hf.and (eventually_all.2 fun i ↦ (x i).cofinite_mem_adicCompletionIntegers)).mono
        fun v hv ↦ by rw [hv.1, indicator_of_mem fun i _ ↦ hv.2 i, Pi.one_apply]
  simp only [VectorFourier.fourierIntegral, dotProductBilin_apply_apply, dotProduct]
  simp_rw [finiteAdeleAddChar_smul_finprod _ (hfx _), hev]
  rw [integral_pi_finiteAdeleSelfDualHaar_finprod hg]
  simp only [adicCompletionPiSelfDualFourier_apply]

/-! ### The adeles -/

open scoped Classical in
/-- **The transform on `𝔸_K^ι` of a product over all places is the product of the local
transforms.** Let `φ` be a Schwartz function on `K_∞^ι` and let `f_v : K_v^ι → ℂ` with
`f_v = 1_{𝒪_v^ι}` for all but finitely many finite places `v`. The self-dual transform on `𝔸_K^ι`
of `φ ⊗ ∏ᶠ v, f_v` is `mixedPiFourier K ι φ ⊗ ∏ᶠ v, 𝓕_v f_v`, where `𝓕_v` is the self-dual transform
on `K_v^ι`. -/
theorem adelePiFourier_adelePiTensor_finprod (φ : 𝓢(ι → mixedSpace K, ℂ))
    {f : ∀ v : HeightOneSpectrum (𝓞 K), (ι → v.adicCompletion K) → ℂ}
    (hf : ∀ᶠ v in cofinite,
      f v = (univ.pi fun _ ↦ (v.adicCompletionIntegers K : Set (v.adicCompletion K))).indicator 1) :
    adelePiFourier K ι (adelePiTensor K φ fun x ↦ ∏ᶠ v, f v fun i ↦ x i v) =
      adelePiTensor K (mixedPiFourier K ι φ) fun y ↦
        ∏ᶠ v, adicCompletionPiSelfDualFourier K ι v (f v) fun i ↦ y i v := by
  rw [adelePiFourier_adelePiTensor]
  exact congrArg _ (funext (fourierIntegral_pi_finiteAdeleSelfDualHaar_finprod hf))

end Pi

end TauCeti.GlobalNumberFields
