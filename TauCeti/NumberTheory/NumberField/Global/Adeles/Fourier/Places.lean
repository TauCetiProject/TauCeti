/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.Finite.Places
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

## Main results

* `TauCeti.GlobalNumberFields.adeleSelfDualFourier_adeleTensor_finprod`:
  `𝓕_sd (φ ⊗ ∏ᶠ v, f_v) = 𝓕_∞ φ ⊗ ∏ᶠ v, 𝓕_v f_v`.
* `TauCeti.GlobalNumberFields.adeleFourier_adeleTensor_finprod`: the same for the normalized
  transform, with the factor `|d_K|^(1/2)`.

## References

* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, in J. W. S. Cassels and
  A. Fröhlich, eds., *Algebraic Number Theory* (1967), §4.1.
* A. Weil, *Basic Number Theory*, Chapter VII, §2.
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

end TauCeti.GlobalNumberFields
