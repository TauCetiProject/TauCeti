/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Haar.RestrictedProduct.Pi
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.AdeleTensor.SchwartzBruhat
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.Finite.Places
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.Analysis.Complex.Circle.BigOperators

/-!
# The Fourier transform of products over the places on `𝔸_K^ι` and on `V_𝔸`

Let `K` be a number field and `ι` a finite type. At a finite place `v`, the transform on `K_v^ι`
for the standard character `ψ_v`, the dot product and the product of the self-dual measures of
`ψ_v` is `adicCompletionPiSelfDualFourier K ι v`.

The swap of coordinates `𝔸_f^ι ≃ Πʳ v, [K_v^ι, O_v^ι]` carries the product of the finite self-dual
measures to the restricted product of the local product measures
(`measurePreserving_addPiRestrictedProductContinuousAddEquiv_finiteAdeleSelfDualHaar`). So for
local functions `f_v : K_v^ι → ℂ` with `f_v = 1_{O_v^ι}` for all but finitely many `v`, the
integral of `x ↦ ∏ᶠ v, f_v (x_v)` over `𝔸_f^ι` is the product of the local integrals
(`integral_pi_finiteAdeleSelfDualHaar_finprod`), and the transform on `𝔸_f^ι` of this function is
`y ↦ ∏ᶠ v, 𝓕_v f_v (y_v)` (`fourierIntegral_pi_finiteAdeleSelfDualHaar_finprod`).

For a Schwartz function `φ` on `K_∞^ι`, the self-dual transform `adelePiFourier` on `𝔸_K^ι`
therefore takes `φ ⊗ ∏ᶠ v, f_v` to `mixedPiFourier K ι φ ⊗ ∏ᶠ v, 𝓕_v f_v`
(`adelePiFourier_adelePiTensor_finprod`). The local transform fixes `1_{O_v^ι}` at every place
not dividing the different (`adicCompletionPiSelfDualFourier_indicator_pi`), so the right side is
again a product over the places of this kind
(`eventually_adicCompletionPiSelfDualFourier_eq_indicator`).

On an adelic vector space `V_𝔸 = 𝔸_K ⊗[K] V` with a nondegenerate bilinear form `B`, a basis `b`
of `V` and its `B`-dual basis `c`, the transform for `ψ (B_𝔸 (·, ·))` and the self-dual measure
takes `φ ⊗ ∏ᶠ v, f_v` read in the coordinates of `c` to `mixedPiFourier K ι φ ⊗ ∏ᶠ v, 𝓕_v f_v`
read in the coordinates of `b` (`fourierIntegral_baseChange_adelePiTensor_finprod`).

## Main definitions

* `TauCeti.GlobalNumberFields.adicCompletionPiSelfDualFourier`: the self-dual transform on
  `K_v^ι` for the dot product.

## Main results

* `measurePreserving_addPiRestrictedProductContinuousAddEquiv_finiteAdeleSelfDualHaar`: the
  product of the finite self-dual measures on `𝔸_f^ι` is the restricted product of the local
  product measures on `K_v^ι`.
* `TauCeti.GlobalNumberFields.fourierIntegral_pi_finiteAdeleSelfDualHaar_finprod`: the transform on
  `𝔸_f^ι` of `∏ᶠ v, f_v` is `∏ᶠ v, 𝓕_v f_v`.
* `TauCeti.GlobalNumberFields.adelePiFourier_adelePiTensor_finprod`: the same on `𝔸_K^ι`.
* `TauCeti.GlobalNumberFields.fourierIntegral_baseChange_adelePiTensor_finprod`: the same on `V_𝔸`
  in the coordinates of a basis and its dual basis.

## References

* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, in J. W. S. Cassels and
  A. Fröhlich, eds., *Algebraic Number Theory* (1967), §4.1.
* A. Weil, *Basic Number Theory*, Chapter VII, §2.
-/

public section

noncomputable section

open Filter IsDedekindDomain IsDedekindDomain.HeightOneSpectrum MeasureTheory Module NumberField
  NumberField.mixedEmbedding SchwartzMap Set Function
open scoped NumberField.AdeleRing TensorProduct nonZeroDivisors

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]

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

/-- **The local transform on `K_v^ι` fixes `1_{𝒪_v^ι}` away from the different**: if `v` does not
divide the different of `K`, the self-dual transform on `K_v^ι` of the indicator of `𝒪_v^ι` is
itself. -/
theorem adicCompletionPiSelfDualFourier_indicator_pi {v : HeightOneSpectrum (𝓞 K)}
    (hv : FractionalIdeal.count K v (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K) = 0) :
    adicCompletionPiSelfDualFourier K ι v
        ((univ.pi fun _ ↦ (v.adicCompletionIntegers K : Set (v.adicCompletion K))).indicator 1) =
      (univ.pi fun _ ↦ (v.adicCompletionIntegers K : Set (v.adicCompletion K))).indicator 1 := by
  have hpi (x : ι → v.adicCompletion K) :
      (univ.pi fun _ ↦ (v.adicCompletionIntegers K : Set (v.adicCompletion K))).indicator
        (1 : (ι → v.adicCompletion K) → ℂ) x =
        ∏ i, (v.adicCompletionIntegers K : Set (v.adicCompletion K)).indicator 1 (x i) := by
    rw [← Finset.coe_univ, indicator_pi_one_apply]
  funext y
  -- the integrand is a product over the coordinates
  have hint (x : ι → v.adicCompletion K) : adicCompletionAddChar K v (-∑ i, x i * y i) •
      (univ.pi fun _ ↦ (v.adicCompletionIntegers K : Set (v.adicCompletion K))).indicator
        (1 : (ι → v.adicCompletion K) → ℂ) x =
        ∏ i, adicCompletionAddChar K v (-(x i * y i)) •
          (v.adicCompletionIntegers K : Set (v.adicCompletion K)).indicator 1 (x i) := by
    simp only [hpi, ← Finset.sum_neg_distrib, AddChar.map_sum_eq_prod, Circle.smul_def,
      Circle.coe_prod, smul_eq_mul, Finset.prod_mul_distrib]
  rw [adicCompletionPiSelfDualFourier_apply, hpi]
  simp_rw [hint]
  rw [integral_fintype_prod_eq_prod fun i t ↦ adicCompletionAddChar K v (-(t * y i)) •
    (v.adicCompletionIntegers K : Set (v.adicCompletion K)).indicator
      (1 : v.adicCompletion K → ℂ) t]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← adicCompletionSelfDualFourier_apply,
    adicCompletionSelfDualFourier_indicator_adicCompletionIntegers hv]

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

/-! ### Adelic vector spaces -/

variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [TopologicalSpace (𝔸[K] ⊗[K] V)] [IsModuleTopology 𝔸[K] (𝔸[K] ⊗[K] V)]
  [MeasurableSpace (𝔸[K] ⊗[K] V)] [BorelSpace (𝔸[K] ⊗[K] V)] {B : LinearMap.BilinForm K V}

open scoped Classical in
/-- **The transform on `V_𝔸` of a product over all places.** Let `B` be a nondegenerate bilinear
form on `V`, `b` a basis of `V` and `c` its `B`-dual basis. For a Schwartz function `φ` on `K_∞^ι`
and `f_v : K_v^ι → ℂ` with `f_v = 1_{𝒪_v^ι}` for all but finitely many finite places `v`, the
transform for `ψ (B_𝔸 (·, ·))` and the self-dual measure of `φ ⊗ ∏ᶠ v, f_v` read in the coordinates
of `c` is `mixedPiFourier K ι φ ⊗ ∏ᶠ v, 𝓕_v f_v` read in the coordinates of `b`, where `𝓕_v` is the
self-dual transform on `K_v^ι`. -/
theorem fourierIntegral_baseChange_adelePiTensor_finprod (hB : B.Nondegenerate) (b : Basis ι K V)
    (φ : 𝓢(ι → mixedSpace K, ℂ))
    {f : ∀ v : HeightOneSpectrum (𝓞 K), (ι → v.adicCompletion K) → ℂ}
    (hf : ∀ᶠ v in cofinite,
      f v = (univ.pi fun _ ↦ (v.adicCompletionIntegers K : Set (v.adicCompletion K))).indicator 1) :
    VectorFourier.fourierIntegral (adeleAddChar K) (adeleTensorSelfDualHaar K V)
        (B.baseChange 𝔸[K])
        ((adelePiTensor K φ fun x ↦ ∏ᶠ v, f v fun i ↦ x i v) ∘
          ((B.dualBasis hB b).baseChange 𝔸[K]).equivFun) =
      (adelePiTensor K (mixedPiFourier K ι φ) fun y ↦
          ∏ᶠ v, adicCompletionPiSelfDualFourier K ι v (f v) fun i ↦ y i v) ∘
        (b.baseChange 𝔸[K]).equivFun := by
  funext y
  rw [fourierIntegral_baseChange_eq_adelePiFourier hB b, comp_apply,
    ← adelePiFourier_adelePiTensor_finprod φ hf]
  refine congrFun (congrArg _ (funext fun x ↦ ?_)) _
  rw [comp_apply, comp_apply, LinearEquiv.apply_symm_apply]

end TauCeti.GlobalNumberFields
