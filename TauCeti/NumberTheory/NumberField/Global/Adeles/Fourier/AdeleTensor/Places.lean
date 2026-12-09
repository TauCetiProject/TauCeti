/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.AdeleTensor.SchwartzBruhat
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.Places

/-!
# The Fourier transform of products over the places on `V_𝔸`

Let `K` be a number field and `V_𝔸 = 𝔸_K ⊗[K] V` an adelic vector space with a nondegenerate
bilinear form `B`, a basis `b` of `V` and its `B`-dual basis `c`, indexed by a finite type `ι`. For
a Schwartz function `φ` on `K_∞^ι` and local functions `f_v : K_v^ι → ℂ` with `f_v = 1_{𝒪_v^ι}` for
all but finitely many finite places `v`, the transform for `ψ (B_𝔸 (·, ·))` and the self-dual
measure takes `φ ⊗ ∏ᶠ v, f_v` read in the coordinates of `c` to
`mixedPiFourier K ι φ ⊗ ∏ᶠ v, 𝓕_v f_v` read in the coordinates of `b`
(`fourierIntegral_baseChange_adelePiTensor_finprod`), where `𝓕_v` is the self-dual transform on
`K_v^ι` (`adicCompletionPiSelfDualFourier`). This combines the statement on `𝔸_K^ι`
(`adelePiFourier_adelePiTensor_finprod`) with the comparison of the two transforms
(`fourierIntegral_baseChange_eq_adelePiFourier`).

## Main results

* `TauCeti.GlobalNumberFields.fourierIntegral_baseChange_adelePiTensor_finprod`: the transform on
  `V_𝔸` of a product over all places, in the coordinates of a basis and its dual basis.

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
