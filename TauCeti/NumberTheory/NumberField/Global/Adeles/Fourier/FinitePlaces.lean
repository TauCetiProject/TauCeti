/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Haar.RestrictedProduct.Integral
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.SelfDual
import TauCeti.NumberTheory.NumberField.Discriminant.Basic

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
(`eventually_adicCompletionSelfDualFourier_eq_indicator`).

## Main definitions

* `TauCeti.GlobalNumberFields.adicCompletionSelfDualFourier`: the Fourier transform on `K_v` for
  `ψ_v` and its self-dual measure.

## Main results

* `TauCeti.GlobalNumberFields.finiteAdeleAddChar_eq_finprod`: `ψ_f (a) = ∏ᶠ v, ψ_v (a_v)`.
* `TauCeti.GlobalNumberFields.integrable_finprod_finiteAdeleSelfDualHaar`: products of integrable
  local functions, almost all equal to `1_{𝒪_v}`, are integrable on `𝔸_f`.
* `TauCeti.GlobalNumberFields.fourierIntegral_finiteAdeleSelfDualHaar_finprod`: the self-dual
  transform of `∏ᶠ v, f_v` is `∏ᶠ v, 𝓕_v f_v`.
* `TauCeti.GlobalNumberFields.finiteAdeleFourier_finprod`: the same for `finiteAdeleFourier`, with
  the factor `|d_K|^(1/2)`.

## References

* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, in J. W. S. Cassels and
  A. Fröhlich, eds., *Algebraic Number Theory* (1967), §3.2 and §4.1.
* A. Weil, *Basic Number Theory*, Chapter VII, §2.
-/

public section

noncomputable section

open Filter IsDedekindDomain IsDedekindDomain.HeightOneSpectrum MeasureTheory NumberField Set
  Function
open scoped nonZeroDivisors

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]

local notation "𝔸f" => FiniteAdeleRing (𝓞 K) K

/-! ### The standard character as a product over the places -/

/-- For every finite adele `a`, `ψ_v (a_v) = 1` for all but finitely many places `v`. -/
theorem hasFiniteMulSupport_adicCompletionAddChar (a : 𝔸f) :
    HasFiniteMulSupport fun v ↦ adicCompletionAddChar K v (a v) :=
  (eventually_cofinite.mp a.cofinite_mem_adicCompletionIntegers).subset fun _ hv ha ↦
    hv (adicCompletionAddChar_apply_of_mem ha)

/-- **`ψ_f` is the product of the local characters**: `ψ_f (a) = ∏ᶠ v, ψ_v (a_v)` for every finite
adele `a`. -/
theorem finiteAdeleAddChar_eq_finprod (a : 𝔸f) :
    finiteAdeleAddChar K a = ∏ᶠ v, adicCompletionAddChar K v (a v) := by
  set S := (eventually_cofinite.mp a.cofinite_mem_adicCompletionIntegers).toFinset
  have hS (w : HeightOneSpectrum (𝓞 K)) (hw : w ∉ S) : a w ∈ w.adicCompletionIntegers K :=
    by_contra fun h ↦ hw ((Finite.mem_toFinset _).mpr h)
  rw [finiteAdeleAddChar_eq_prod a S hS]
  exact (finprod_eq_prod_of_mulSupport_subset _ fun w hw ↦
    by_contra fun hwS ↦ hw (adicCompletionAddChar_apply_of_mem (hS w hwS))).symm

/-! ### The local transforms -/

variable (K) in
/-- **The self-dual Fourier transform at a finite place**:
`𝓕_v f (y) = ∫ ψ_v (-x y) f (x) dx_v` on `K_v`, for the standard character `ψ_v` and its
self-dual measure `N(𝔇_v)^(-1/2) dx_v`. -/
def adicCompletionSelfDualFourier (v : HeightOneSpectrum (𝓞 K)) (f : v.adicCompletion K → ℂ) :
    v.adicCompletion K → ℂ :=
  Fourier.fourierIntegral (adicCompletionAddChar K v) (adicCompletionAddChar K v).selfDualMeasure f

theorem adicCompletionSelfDualFourier_apply (v : HeightOneSpectrum (𝓞 K))
    (f : v.adicCompletion K → ℂ) (y : v.adicCompletion K) :
    adicCompletionSelfDualFourier K v f y =
      ∫ x, adicCompletionAddChar K v (-(x * y)) • f x
        ∂(adicCompletionAddChar K v).selfDualMeasure :=
  (rfl)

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

/-! ### Products over the places -/

/-- **Products over the places are integrable**: if every `f_v` is integrable for the self-dual
measure of `ψ_v` and `f_v = 1_{𝒪_v}` for all but finitely many `v`, then `x ↦ ∏ᶠ v, f_v (x_v)` is
integrable on `𝔸_f` for the finite self-dual measure. -/
theorem integrable_finprod_finiteAdeleSelfDualHaar {𝕜 : Type*} [RCLike 𝕜]
    {f : ∀ v : HeightOneSpectrum (𝓞 K), v.adicCompletion K → 𝕜}
    (hfi : ∀ v, Integrable (f v) (adicCompletionAddChar K v).selfDualMeasure)
    (hf : ∀ᶠ v in cofinite, f v = (v.adicCompletionIntegers K : Set _).indicator 1) :
    Integrable (fun x : 𝔸f ↦ ∏ᶠ v, f v (x v)) (finiteAdeleSelfDualHaar K) := by
  rw [finiteAdeleSelfDualHaar_def]
  exact integrable_restrictedAddHaar_finprod _ _ _ hfi hf

/-- At a finite adele `x`, the product `∏ᶠ v, f_v (x_v)` has only finitely many factors different
from one when `f_v = 1_{𝒪_v}` for all but finitely many `v`. -/
theorem hasFiniteMulSupport_apply_of_eventually_eq_indicator {M : Type*} [Zero M] [One M]
    {f : ∀ v : HeightOneSpectrum (𝓞 K), v.adicCompletion K → M}
    (hf : ∀ᶠ v in cofinite, f v = (v.adicCompletionIntegers K : Set _).indicator 1) (x : 𝔸f) :
    HasFiniteMulSupport fun v ↦ f v (x v) :=
  eventually_cofinite.mp <| (hf.and x.cofinite_mem_adicCompletionIntegers).mono fun _ h ↦ by
    dsimp only
    rw [h.1, indicator_of_mem h.2, Pi.one_apply]

/-- The integrand of the transform of a product over the places is the product over the places of
the local integrands: if `f_v = 1_{𝒪_v}` for all but finitely many places `v`, then
`ψ_f (-x y) ∏ᶠ v, f_v (x_v) = ∏ᶠ v, ψ_v (-x_v y_v) f_v (x_v)` for all finite adeles `x` and `y`. -/
theorem finiteAdeleAddChar_neg_mul_smul_finprod
    {f : ∀ v : HeightOneSpectrum (𝓞 K), v.adicCompletion K → ℂ}
    (hf : ∀ᶠ v in cofinite, f v = (v.adicCompletionIntegers K : Set _).indicator 1) (x y : 𝔸f) :
    finiteAdeleAddChar K (-(x * y)) • ∏ᶠ v, f v (x v) =
      ∏ᶠ v, adicCompletionAddChar K v (-(x v * y v)) • f v (x v) := by
  have hψ := hasFiniteMulSupport_adicCompletionAddChar (-(x * y))
  have hc : ((∏ᶠ v, adicCompletionAddChar K v ((-(x * y)) v) : Circle) : ℂ) =
      ∏ᶠ v, (adicCompletionAddChar K v ((-(x * y)) v) : ℂ) :=
    map_finprod Circle.coeHom hψ
  rw [finiteAdeleAddChar_eq_finprod, Circle.smul_def, smul_eq_mul, hc,
    ← finprod_mul_distrib (hψ.subset fun _ hv h ↦ hv (by beta_reduce at h; rw [h, Circle.coe_one]))
      (hasFiniteMulSupport_apply_of_eventually_eq_indicator hf x)]
  refine finprod_congr fun v ↦ ?_
  rw [← zero_sub, FiniteAdeleRing.sub_apply, FiniteAdeleRing.zero_apply, FiniteAdeleRing.mul_apply,
    zero_sub, Circle.smul_def, smul_eq_mul]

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

end TauCeti.GlobalNumberFields
