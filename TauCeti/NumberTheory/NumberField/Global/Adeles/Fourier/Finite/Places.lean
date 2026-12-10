/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Haar.RestrictedProduct.Integral
public import TauCeti.MeasureTheory.Measure.Haar.RestrictedProduct.Pi
public import TauCeti.NumberTheory.LocalField.AddChar.PairingSelfDual
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.SelfDual
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.Analysis.Complex.Circle.BigOperators
import TauCeti.LinearAlgebra.Matrix.Dual.Basic
import TauCeti.NumberTheory.LocalField.AddChar.Fourier
import TauCeti.NumberTheory.NumberField.Discriminant.Basic
import TauCeti.LinearAlgebra.BilinearForm.BaseChange
import TauCeti.LinearAlgebra.BilinearForm.Dual.BaseChange
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ProductFormula

/-!
# The finite-adele Fourier transform of a product over the places

Let `K` be a number field. At a finite place `v` the standard character `ψ_v`
(`TauCeti.GlobalNumberFields.adicCompletionAddChar`) and its self-dual measure
`N(𝔇_v)^(-1/2) dx_v` give the local Fourier transform
`𝓕_v f (y) = ∫ ψ_v (-x y) f (x) dx_v` on `K_v` (`adicCompletionSelfDualFourier`). The standard
character of the finite adeles is the product `ψ_f (a) = ∏ᶠ v, ψ_v (a_v)`
(`finiteAdeleAddChar_eq_finprod`), and the finite self-dual measure `finiteAdeleSelfDualHaar` is
the restricted product of the local self-dual measures.

So for local functions `f_v : K_v → ℂ` with `f_v = 1_{𝒪_v}` for all but finitely many `v`, the
Fourier transform on `𝔸_f` of `x ↦ ∏ᶠ v, f_v (x_v)` for `ψ_f` and the self-dual measure is
`y ↦ ∏ᶠ v, 𝓕_v f_v (y_v)` (`fourierIntegral_finiteAdeleSelfDualHaar_finprod`). For the normalized
transform `finiteAdeleFourier` (measure `μ_f`, giving `Ô` mass one) the same product picks up the
factor `|d_K|^(1/2)` (`finiteAdeleFourier_finprod`). The local transform fixes `1_{𝒪_v}` at every
place not dividing the different (`adicCompletionSelfDualFourier_indicator_adicCompletionIntegers`),
so the local transforms `𝓕_v f_v` are again `1_{𝒪_v}` for all but finitely many `v`
(`eventually_adicCompletionSelfDualFourier_eq_indicator`). The local transform takes locally
constant compactly supported functions to locally constant compactly supported functions
(`isLocallyConstant_adicCompletionSelfDualFourier`,
`hasCompactSupport_adicCompletionSelfDualFourier`).

The same holds on `𝔸_f^ι` for a finite type `ι`. At a finite place `v`, the transform on `K_v^ι`
for `ψ_v`, the dot product and the product of the self-dual measures of `ψ_v` is
`adicCompletionPiSelfDualFourier K ι v`; it takes `x ↦ ∏ᵢ gᵢ (xᵢ)` to `y ↦ ∏ᵢ 𝓕_v gᵢ (yᵢ)`
(`adicCompletionPiSelfDualFourier_prod`), so it fixes `1_{𝒪_v^ι}` at every place not dividing the
different (`adicCompletionPiSelfDualFourier_indicator_pi`), and it preserves locally constant
compactly supported functions (`isLocallyConstant_adicCompletionPiSelfDualFourier`,
`hasCompactSupport_adicCompletionPiSelfDualFourier`). The swap of coordinates
`𝔸_f^ι ≃ Πʳ v, [K_v^ι, 𝒪_v^ι]` carries the product of the finite self-dual measures to the
restricted product of the local product measures
(`measurePreserving_addPiRestrictedProductContinuousAddEquiv_finiteAdeleSelfDualHaar`). So for
`f_v : K_v^ι → ℂ` with `f_v = 1_{𝒪_v^ι}` for all but finitely many `v`, the transform on `𝔸_f^ι` of
`x ↦ ∏ᶠ v, f_v (x_v)` for `ψ_f` and the dot product is `y ↦ ∏ᶠ v, 𝓕_v f_v (y_v)`
(`fourierIntegral_pi_finiteAdeleSelfDualHaar_finprod`).

For a finite-dimensional `K`-vector space `V` with a bilinear form `B`, the transform on
`K_v ⊗[K] V` for `ψ_v (B_v (·, ·))`, with `B_v` the base change of `B`, and the self-dual measure
of `B_v` (`AddChar.pairingSelfDualMeasure`) is `adicCompletionTensorSelfDualFourier K B v`. In the
coordinates of a basis `b` of `V` the self-dual measure is `|det G_b|_v^(1/2)` times the product
of the self-dual measures of `K_v`, where `G_b` is the Gram matrix of `B` in `b`
(`pairingSelfDualMeasure_baseChange_adicCompletion`). For nondegenerate `B` with `B`-dual basis `c`
of `b`, the transform read in the coordinates of `b` is `|det G_b|_v^(-1/2)` times
`adicCompletionPiSelfDualFourier K ι v` of the function read in the coordinates of `c`
(`adicCompletionTensorSelfDualFourier_comp_equivFun_symm`). As `det G_b` is a nonzero element of
`K`, `|det G_b|_v = 1` for all but finitely many `v`
(`eventually_normalizedAbsoluteValue_det_toMatrix_eq_one`), and there the constant is `1`
(`eventually_pairingSelfDualMeasure_baseChange_adicCompletion`,
`eventually_adicCompletionTensorSelfDualFourier_comp_equivFun_symm`).

## Main definitions

* `TauCeti.GlobalNumberFields.adicCompletionSelfDualFourier`: the Fourier transform on `K_v` for
  `ψ_v` and its self-dual measure.
* `TauCeti.GlobalNumberFields.adicCompletionPiSelfDualFourier`: the self-dual transform on
  `K_v^ι` for the dot product.
* `TauCeti.GlobalNumberFields.adicCompletionTensorSelfDualFourier`: the self-dual transform on
  `K_v ⊗[K] V` for the base change of a bilinear form.

## Main results

* `TauCeti.GlobalNumberFields.integrable_finiteAdeleSelfDualHaar_finprod`: products of integrable
  local functions, almost all equal to `1_{𝒪_v}`, are integrable on `𝔸_f`.
* `TauCeti.GlobalNumberFields.fourierIntegral_finiteAdeleSelfDualHaar_finprod`: the self-dual
  transform of `∏ᶠ v, f_v` is `∏ᶠ v, 𝓕_v f_v`.
* `TauCeti.GlobalNumberFields.finiteAdeleFourier_finprod`: the same for `finiteAdeleFourier`, with
  the factor `|d_K|^(1/2)`.
* `measurePreserving_addPiRestrictedProductContinuousAddEquiv_finiteAdeleSelfDualHaar`: the
  product of the finite self-dual measures on `𝔸_f^ι` is the restricted product of the local
  product measures on `K_v^ι`.
* `TauCeti.GlobalNumberFields.fourierIntegral_pi_finiteAdeleSelfDualHaar_finprod`: the transform on
  `𝔸_f^ι` of `∏ᶠ v, f_v` is `∏ᶠ v, 𝓕_v f_v`.
* `TauCeti.GlobalNumberFields.adicCompletionTensorSelfDualFourier_comp_equivFun_symm`: the
  transform on `K_v ⊗[K] V` in the coordinates of a basis and its dual basis, and
  `eventually_adicCompletionTensorSelfDualFourier_comp_equivFun_symm`: without constant at all but
  finitely many places.

## References

* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, in J. W. S. Cassels and
  A. Fröhlich, eds., *Algebraic Number Theory* (1967), §3.2 and §4.1.
* A. Weil, *Basic Number Theory*, Chapter II, §3, Chapter IV, §1 and Chapter VII, §2.
-/

public section

noncomputable section

open Filter IsDedekindDomain IsDedekindDomain.HeightOneSpectrum MeasureTheory Module NumberField
  Set Function
open scoped nonZeroDivisors TensorProduct ENNReal

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]

local notation "𝔸f" => FiniteAdeleRing (𝓞 K) K

/-! ### The local transforms -/

variable (K) in
/-- **The self-dual Fourier transform at a finite place**:
`𝓕_v f (y) = ∫ ψ_v (-x y) f (x) dx_v` on `K_v`, for the standard character `ψ_v` and its
self-dual measure `N(𝔇_v)^(-1/2) dx_v`. -/
def adicCompletionSelfDualFourier (v : HeightOneSpectrum (𝓞 K)) (f : v.adicCompletion K → ℂ) :
    v.adicCompletion K → ℂ :=
  Fourier.fourierIntegral (adicCompletionAddChar K v) (adicCompletionAddChar K v).selfDualMeasure f

theorem adicCompletionSelfDualFourier_eq_fourierIntegral (v : HeightOneSpectrum (𝓞 K))
    (f : v.adicCompletion K → ℂ) :
    adicCompletionSelfDualFourier K v f =
      Fourier.fourierIntegral (adicCompletionAddChar K v)
        (adicCompletionAddChar K v).selfDualMeasure f :=
  (rfl)

theorem adicCompletionSelfDualFourier_apply (v : HeightOneSpectrum (𝓞 K))
    (f : v.adicCompletion K → ℂ) (y : v.adicCompletion K) :
    adicCompletionSelfDualFourier K v f y =
      ∫ x, adicCompletionAddChar K v (-(x * y)) • f x
        ∂(adicCompletionAddChar K v).selfDualMeasure :=
  Fourier.fourierIntegral_def _ _ _ _

/-- **The local transform fixes `1_{𝒪_v}` away from the different**: if `v` does not divide the
different of `K`, the self-dual transform of the indicator of `𝒪_v` is itself. -/
theorem adicCompletionSelfDualFourier_indicator_adicCompletionIntegers
    {v : HeightOneSpectrum (𝓞 K)}
    (hv : FractionalIdeal.count K v (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K) = 0) :
    adicCompletionSelfDualFourier K v ((v.adicCompletionIntegers K : Set _).indicator 1) =
      (v.adicCompletionIntegers K : Set _).indicator 1 := by
  have hμ : (adicCompletionAddChar K v).selfDualMeasure (v.adicCompletionIntegers K) = 1 := by
    rw [selfDualMeasure_adicCompletionAddChar_adicCompletionIntegers, hv]
    simp
  rw [coe_adicCompletionIntegers_eq_integer] at hμ ⊢
  exact AddChar.fourierIntegral_indicator_integer continuous_adicCompletionAddChar
    adicCompletionAddChar_ne_one (conductorExponent_adicCompletionAddChar.trans hv) _ hμ

variable (K) in
/-- The self-dual transform at `v` fixes `1_{𝒪_v}` for all but finitely many places `v`. -/
theorem eventually_adicCompletionSelfDualFourier_indicator_adicCompletionIntegers :
    ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite,
      adicCompletionSelfDualFourier K v ((v.adicCompletionIntegers K : Set _).indicator 1) =
        (v.adicCompletionIntegers K : Set _).indicator 1 :=
  (FractionalIdeal.finite_factors
    (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K)).mono fun _ hv ↦
      adicCompletionSelfDualFourier_indicator_adicCompletionIntegers hv

/-- If `f_v = 1_{𝒪_v}` for all but finitely many places `v`, then so is its self-dual
transform `𝓕_v f_v`. -/
theorem eventually_adicCompletionSelfDualFourier_eq_indicator
    {f : ∀ v : HeightOneSpectrum (𝓞 K), v.adicCompletion K → ℂ}
    (hf : ∀ᶠ v in cofinite, f v = (v.adicCompletionIntegers K : Set _).indicator 1) :
    ∀ᶠ v in cofinite, adicCompletionSelfDualFourier K v (f v) =
      (v.adicCompletionIntegers K : Set _).indicator 1 := by
  filter_upwards [hf, eventually_adicCompletionSelfDualFourier_indicator_adicCompletionIntegers K]
    with v hv hv'
  rw [hv, hv']

/-- The self-dual transform at `v` of a compactly supported function on `K_v` is locally
constant. -/
theorem isLocallyConstant_adicCompletionSelfDualFourier {v : HeightOneSpectrum (𝓞 K)}
    {f : v.adicCompletion K → ℂ} (hfc : HasCompactSupport f) :
    IsLocallyConstant (adicCompletionSelfDualFourier K v f) := by
  rw [adicCompletionSelfDualFourier_eq_fourierIntegral]
  exact AddChar.isLocallyConstant_fourierIntegral continuous_adicCompletionAddChar _ hfc

/-- The self-dual transform at `v` of a locally constant compactly supported function on `K_v` has
compact support. -/
theorem hasCompactSupport_adicCompletionSelfDualFourier {v : HeightOneSpectrum (𝓞 K)}
    {f : v.adicCompletion K → ℂ} (hf : IsLocallyConstant f) (hfc : HasCompactSupport f) :
    HasCompactSupport (adicCompletionSelfDualFourier K v f) := by
  rw [adicCompletionSelfDualFourier_eq_fourierIntegral]
  exact AddChar.hasCompactSupport_fourierIntegral adicCompletionAddChar_ne_one _ hf hfc

/-! ### Products over the places -/

/-- **Products over the places are integrable**: if every `f_v` is integrable for the self-dual
measure of `ψ_v` and `f_v = 1_{𝒪_v}` for all but finitely many `v`, then `x ↦ ∏ᶠ v, f_v (x_v)` is
integrable on `𝔸_f` for the finite self-dual measure. -/
theorem integrable_finiteAdeleSelfDualHaar_finprod {𝕜 : Type*} [RCLike 𝕜]
    {f : ∀ v : HeightOneSpectrum (𝓞 K), v.adicCompletion K → 𝕜}
    (hfi : ∀ v, Integrable (f v) (adicCompletionAddChar K v).selfDualMeasure)
    (hf : ∀ᶠ v in cofinite, f v = (v.adicCompletionIntegers K : Set _).indicator 1) :
    Integrable (fun x : 𝔸f ↦ ∏ᶠ v, f v (x v)) (finiteAdeleSelfDualHaar K) := by
  rw [finiteAdeleSelfDualHaar_def]
  exact integrable_restrictedAddHaar_finprod _ _ _ hfi hf

/-- The standard character of the finite adeles times a product over the places is the product
over the places of the local characters times the factors: if `g_v = 1` for all but finitely many
places `v`, then `ψ_f (a) ∏ᶠ v, g_v = ∏ᶠ v, ψ_v (a_v) g_v` for every finite adele `a`. -/
theorem finiteAdeleAddChar_smul_finprod (a : 𝔸f) {g : HeightOneSpectrum (𝓞 K) → ℂ}
    (hg : HasFiniteMulSupport g) :
    finiteAdeleAddChar K a • ∏ᶠ v, g v = ∏ᶠ v, adicCompletionAddChar K v (a v) • g v := by
  have hψ := hasFiniteMulSupport_adicCompletionAddChar a
  -- the coercion `Circle → ℂ` is a monoid hom, so it commutes with the finite product
  have hc : ((∏ᶠ v, adicCompletionAddChar K v (a v) : Circle) : ℂ) =
      ∏ᶠ v, (adicCompletionAddChar K v (a v) : ℂ) :=
    map_finprod Circle.coeHom hψ
  have hψℂ : HasFiniteMulSupport fun v ↦ (adicCompletionAddChar K v (a v) : ℂ) :=
    hψ.subset fun _ hv h ↦ hv (by simp_all)
  rw [finiteAdeleAddChar_eq_finprod, Circle.smul_def, smul_eq_mul, hc,
    ← finprod_mul_distrib hψℂ hg]
  simp only [Circle.smul_def, smul_eq_mul]

/-- The integrand of the transform of a product over the places is the product over the places of
the local integrands: if `f_v = 1_{𝒪_v}` for all but finitely many places `v`, then
`ψ_f (-x y) ∏ᶠ v, f_v (x_v) = ∏ᶠ v, ψ_v (-x_v y_v) f_v (x_v)` for all finite adeles `x` and `y`. -/
theorem finiteAdeleAddChar_neg_mul_smul_finprod
    {f : ∀ v : HeightOneSpectrum (𝓞 K), v.adicCompletion K → ℂ}
    (hf : ∀ᶠ v in cofinite, f v = (v.adicCompletionIntegers K : Set _).indicator 1) (x y : 𝔸f) :
    finiteAdeleAddChar K (-(x * y)) • ∏ᶠ v, f v (x v) =
      ∏ᶠ v, adicCompletionAddChar K v (-(x v * y v)) • f v (x v) := by
  refine (finiteAdeleAddChar_smul_finprod (g := fun v ↦ f v (x v)) _
    (RestrictedProduct.hasFiniteMulSupport_apply_of_eventually_eq_indicator hf x)).trans
    (finprod_congr fun v ↦ ?_)
  rw [FiniteAdeleRing.neg_apply, FiniteAdeleRing.mul_apply]

/-- **The self-dual transform of a product over the places is the product of the local
transforms.** Let `f_v : K_v → ℂ` with `f_v = 1_{𝒪_v}` for all but finitely many places `v`. The
Fourier transform on `𝔸_f` of `x ↦ ∏ᶠ v, f_v (x_v)`, for the standard character `ψ_f` and the
finite self-dual measure, is `y ↦ ∏ᶠ v, 𝓕_v f_v (y_v)`. -/
theorem fourierIntegral_finiteAdeleSelfDualHaar_finprod
    {f : ∀ v : HeightOneSpectrum (𝓞 K), v.adicCompletion K → ℂ}
    (hf : ∀ᶠ v in cofinite, f v = (v.adicCompletionIntegers K : Set _).indicator 1) (y : 𝔸f) :
    Fourier.fourierIntegral (finiteAdeleAddChar K) (finiteAdeleSelfDualHaar K)
        (fun x ↦ ∏ᶠ v, f v (x v)) y =
      ∏ᶠ v, adicCompletionSelfDualFourier K v (f v) (y v) := by
  -- off finitely many places the local integrand `ψ_v (-t y_v) f_v (t)` is `1_{𝒪_v} (t)`
  have hg : ∀ᶠ v in cofinite, (fun t ↦ adicCompletionAddChar K v (-(t * y v)) • f v t) =
      (v.adicCompletionIntegers K : Set _).indicator 1 := by
    filter_upwards [hf, y.cofinite_mem_adicCompletionIntegers] with v hv hy
    ext t
    by_cases ht : t ∈ v.adicCompletionIntegers K
    · rw [hv, indicator_of_mem ht, adicCompletionAddChar_apply_of_mem
        (neg_mem (mul_mem ht hy)), one_smul]
    · rw [hv, indicator_of_notMem ht, smul_zero]
  rw [Fourier.fourierIntegral_def, finiteAdeleSelfDualHaar_def]
  simp_rw [finiteAdeleAddChar_neg_mul_smul_finprod hf]
  exact integral_restrictedAddHaar_finprod _ _ _ hg

/-- **The normalized finite transform of a product over the places.** Let `f_v : K_v → ℂ` with
`f_v = 1_{𝒪_v}` for all but finitely many places `v`. Then
`finiteAdeleFourier K (∏ᶠ v, f_v) (y) = |d_K|^(1/2) ∏ᶠ v, 𝓕_v f_v (y_v)`, where `𝓕_v` is the
self-dual transform at `v`. -/
theorem finiteAdeleFourier_finprod {f : ∀ v : HeightOneSpectrum (𝓞 K), v.adicCompletion K → ℂ}
    (hf : ∀ᶠ v in cofinite, f v = (v.adicCompletionIntegers K : Set _).indicator 1) (y : 𝔸f) :
    finiteAdeleFourier K (fun x ↦ ∏ᶠ v, f v (x v)) y =
      √|(discr K : ℝ)| * ∏ᶠ v, adicCompletionSelfDualFourier K v (f v) (y v) := by
  have h := integral_finiteAdeleSelfDualHaar_eq_mul_finiteAdeleFourier
    (fun x ↦ ∏ᶠ v, f v (x v)) y
  rw [← Fourier.fourierIntegral_def, fourierIntegral_finiteAdeleSelfDualHaar_finprod hf] at h
  have hs : (√|(discr K : ℝ)| : ℂ) ≠ 0 := by exact_mod_cast (sqrt_abs_cast_discr_pos K).ne'
  rw [h, Complex.ofReal_inv, ← mul_assoc, mul_inv_cancel₀ hs, one_mul]

section Pi

variable {ι : Type*} [Fintype ι]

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

/-- The self-dual transform on `K_v^ι` of a compactly supported function is locally constant. -/
theorem isLocallyConstant_adicCompletionPiSelfDualFourier {v : HeightOneSpectrum (𝓞 K)}
    {f : (ι → v.adicCompletion K) → ℂ} (hfc : HasCompactSupport f) :
    IsLocallyConstant (adicCompletionPiSelfDualFourier K ι v f) := by
  rw [adicCompletionPiSelfDualFourier_eq_fourierIntegral]
  exact VectorFourier.isLocallyConstant_fourierIntegral_of_hasCompactSupport
    continuous_adicCompletionAddChar _ _ hfc

/-- The self-dual transform on `K_v^ι` of a locally constant compactly supported function has
compact support. -/
theorem hasCompactSupport_adicCompletionPiSelfDualFourier {v : HeightOneSpectrum (𝓞 K)}
    {f : (ι → v.adicCompletion K) → ℂ} (hf : IsLocallyConstant f) (hfc : HasCompactSupport f) :
    HasCompactSupport (adicCompletionPiSelfDualFourier K ι v f) := by
  rw [adicCompletionPiSelfDualFourier_eq_fourierIntegral]
  exact VectorFourier.hasCompactSupport_fourierIntegral_of_isLocallyConstant
    continuous_adicCompletionAddChar adicCompletionAddChar_ne_one
    (TauCeti.dotProductBilin_isPerfPair _ ι).nondegenerate _ hf hfc

/-! ### Products over the places on `𝔸_f^ι` -/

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

end Pi

section Tensor

/-! ### The local transforms on `K_v ⊗[K] V` -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {V : Type*} [AddCommGroup V] [Module K V]

variable [FiniteDimensional K V]

variable (K) in
/-- **The self-dual Fourier transform on `K_v ⊗[K] V`**: for a bilinear form `B` on `V`, the
transform `𝓕_v f (y) = ∫ ψ_v (-B_v x y) f (x) dx` for the base change `B_v` of `B` to `K_v` and
the self-dual measure of `B_v` for `ψ_v` (`AddChar.pairingSelfDualMeasure`). -/
def adicCompletionTensorSelfDualFourier (B : LinearMap.BilinForm K V)
    (v : HeightOneSpectrum (𝓞 K)) [MeasurableSpace (v.adicCompletion K ⊗[K] V)]
    (f : v.adicCompletion K ⊗[K] V → ℂ) :
    v.adicCompletion K ⊗[K] V → ℂ :=
  VectorFourier.fourierIntegral (adicCompletionAddChar K v)
    (AddChar.pairingSelfDualMeasure (adicCompletionAddChar K v) (B.baseChange (v.adicCompletion K)))
    (B.baseChange (v.adicCompletion K)) f

/-- Unfolding `adicCompletionTensorSelfDualFourier` to the transform for `ψ_v (B_v (·, ·))` and the
self-dual measure of `B_v`. -/
theorem adicCompletionTensorSelfDualFourier_eq_fourierIntegral (B : LinearMap.BilinForm K V)
    (v : HeightOneSpectrum (𝓞 K)) [MeasurableSpace (v.adicCompletion K ⊗[K] V)]
    (f : v.adicCompletion K ⊗[K] V → ℂ) :
    adicCompletionTensorSelfDualFourier K B v f =
      VectorFourier.fourierIntegral (adicCompletionAddChar K v)
        (AddChar.pairingSelfDualMeasure (adicCompletionAddChar K v)
          (B.baseChange (v.adicCompletion K)))
        (B.baseChange (v.adicCompletion K)) f :=
  (rfl)

omit [FiniteDimensional K V] in
/-- **The Gram determinant is a unit at almost all places**: for a nondegenerate `B` and a basis `b`
of `V`, the Gram determinant of `B` in `b` has normalized absolute value `1` at all but finitely
many `v`. -/
theorem eventually_normalizedAbsoluteValue_det_toMatrix_eq_one {B : LinearMap.BilinForm K V}
    (hB : B.Nondegenerate) (b : Basis ι K V) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite, normalizedAbsoluteValue (v.adicCompletion K)
      (algebraMap K (v.adicCompletion K) (LinearMap.BilinForm.toMatrix b B).det) = 1 :=
  hasFiniteMulSupport_iff_eventually_eq_one.1
    (hasFiniteMulSupport_normalizedAbsoluteValue_algebraMap (𝓞 K)
      ((LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).1 hB))

/-- **The self-dual measure on `K_v ⊗[K] V` in coordinates**: for a basis `b` of `V`, the
self-dual measure of `B_v` is `|det G_b|_v^(1/2)` times the product of the self-dual measures of
`K_v` in the coordinates of `b`, where `G_b` is the Gram matrix of `B` in `b`. -/
theorem pairingSelfDualMeasure_baseChange_adicCompletion (B : LinearMap.BilinForm K V)
    (b : Basis ι K V) (v : HeightOneSpectrum (𝓞 K)) [TopologicalSpace (v.adicCompletion K ⊗[K] V)]
    [IsModuleTopology (v.adicCompletion K) (v.adicCompletion K ⊗[K] V)]
    [MeasurableSpace (v.adicCompletion K ⊗[K] V)] [BorelSpace (v.adicCompletion K ⊗[K] V)] :
    AddChar.pairingSelfDualMeasure (adicCompletionAddChar K v)
        (B.baseChange (v.adicCompletion K)) =
      (NNReal.sqrt (normalizedAbsoluteValue (v.adicCompletion K)
          (algebraMap K (v.adicCompletion K) (LinearMap.BilinForm.toMatrix b B).det)) : ℝ≥0∞) •
        (Measure.pi fun _ : ι ↦ (adicCompletionAddChar K v).selfDualMeasure).map
          (b.baseChange (v.adicCompletion K)).equivFun.symm := by
  rw [AddChar.pairingSelfDualMeasure_eq_smul_map _ _ (b.baseChange (v.adicCompletion K)),
    LinearMap.BilinForm.det_toMatrix_baseChange]

omit [DecidableEq ι] in
/-- **At almost all places the self-dual measure is the coordinate measure**: for a nondegenerate
`B` and a basis `b` of `V`, for all but finitely many `v` the self-dual measure of `B_v` is the
product of the self-dual measures of `K_v` in the coordinates of `b`. -/
theorem eventually_pairingSelfDualMeasure_baseChange_adicCompletion
    [∀ v : HeightOneSpectrum (𝓞 K), TopologicalSpace (v.adicCompletion K ⊗[K] V)]
    [∀ v : HeightOneSpectrum (𝓞 K),
      IsModuleTopology (v.adicCompletion K) (v.adicCompletion K ⊗[K] V)]
    [∀ v : HeightOneSpectrum (𝓞 K), MeasurableSpace (v.adicCompletion K ⊗[K] V)]
    [∀ v : HeightOneSpectrum (𝓞 K), BorelSpace (v.adicCompletion K ⊗[K] V)]
    {B : LinearMap.BilinForm K V} (hB : B.Nondegenerate) (b : Basis ι K V) :
    ∀ᶠ v in cofinite, AddChar.pairingSelfDualMeasure (adicCompletionAddChar K v)
        (B.baseChange (v.adicCompletion K)) =
      (Measure.pi fun _ : ι ↦ (adicCompletionAddChar K v).selfDualMeasure).map
        (b.baseChange (v.adicCompletion K)).equivFun.symm := by
  classical
  filter_upwards [eventually_normalizedAbsoluteValue_det_toMatrix_eq_one hB b] with v hv
  rw [pairingSelfDualMeasure_baseChange_adicCompletion B b, hv]
  simp

/-- **The transform on `K_v ⊗[K] V` in coordinates**: for a nondegenerate `B`, a basis `b` of `V`
and its `B`-dual basis `c`, the self-dual transform on `K_v ⊗[K] V` for `ψ_v (B_v (·, ·))`, read in
the coordinates of `b`, is `|det G_b|_v^(-1/2)` times the self-dual transform on `K_v^ι` for the dot
product of `f` read in the coordinates of `c`. -/
theorem adicCompletionTensorSelfDualFourier_comp_equivFun_symm {B : LinearMap.BilinForm K V}
    (hB : B.Nondegenerate) (b : Basis ι K V) (v : HeightOneSpectrum (𝓞 K))
    [TopologicalSpace (v.adicCompletion K ⊗[K] V)]
    [IsModuleTopology (v.adicCompletion K) (v.adicCompletion K ⊗[K] V)]
    [MeasurableSpace (v.adicCompletion K ⊗[K] V)] [BorelSpace (v.adicCompletion K ⊗[K] V)]
    (f : v.adicCompletion K ⊗[K] V → ℂ) :
    adicCompletionTensorSelfDualFourier K B v f ∘
        (b.baseChange (v.adicCompletion K)).equivFun.symm =
      (NNReal.sqrt (normalizedAbsoluteValue (v.adicCompletion K)
          (algebraMap K (v.adicCompletion K) (LinearMap.BilinForm.toMatrix b B).det)) : ℝ)⁻¹ •
        adicCompletionPiSelfDualFourier K ι v
          (f ∘ ((B.dualBasis hB b).baseChange (v.adicCompletion K)).equivFun.symm) := by
  funext t
  rw [comp_apply, adicCompletionTensorSelfDualFourier_eq_fourierIntegral,
    AddChar.fourierIntegral_pairingSelfDualMeasure_equivFun_symm _
      (hB.baseChange (v.adicCompletion K)), LinearMap.BilinForm.dualBasis_baseChange,
    LinearMap.BilinForm.det_toMatrix_baseChange, Pi.smul_apply,
    adicCompletionPiSelfDualFourier_eq_fourierIntegral]

/-- **At almost all places the transform on `K_v ⊗[K] V` is the coordinate transform**: for a
nondegenerate `B`, a basis `b` of `V` and its `B`-dual basis `c`, for all but finitely many `v`
and every `f`, the self-dual transform of `f` on `K_v ⊗[K] V`, read in the coordinates of `b`, is
the self-dual transform on `K_v^ι` of `f` read in the coordinates of `c`. -/
theorem eventually_adicCompletionTensorSelfDualFourier_comp_equivFun_symm
    [∀ v : HeightOneSpectrum (𝓞 K), TopologicalSpace (v.adicCompletion K ⊗[K] V)]
    [∀ v : HeightOneSpectrum (𝓞 K),
      IsModuleTopology (v.adicCompletion K) (v.adicCompletion K ⊗[K] V)]
    [∀ v : HeightOneSpectrum (𝓞 K), MeasurableSpace (v.adicCompletion K ⊗[K] V)]
    [∀ v : HeightOneSpectrum (𝓞 K), BorelSpace (v.adicCompletion K ⊗[K] V)]
    {B : LinearMap.BilinForm K V} (hB : B.Nondegenerate) (b : Basis ι K V) :
    ∀ᶠ v in cofinite, ∀ f : v.adicCompletion K ⊗[K] V → ℂ,
      adicCompletionTensorSelfDualFourier K B v f ∘
          (b.baseChange (v.adicCompletion K)).equivFun.symm =
        adicCompletionPiSelfDualFourier K ι v
          (f ∘ ((B.dualBasis hB b).baseChange (v.adicCompletion K)).equivFun.symm) := by
  filter_upwards [eventually_normalizedAbsoluteValue_det_toMatrix_eq_one hB b] with v hv f
  rw [adicCompletionTensorSelfDualFourier_comp_equivFun_symm hB b, hv]
  simp

end Tensor

end TauCeti.GlobalNumberFields
