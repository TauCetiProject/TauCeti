/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.Dual.BaseChange
public import TauCeti.NumberTheory.NumberField.Global.Adeles.AdeleTensor.Haar
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.SelfDual

import Mathlib.MeasureTheory.Integral.Pi

/-!
# The Fourier transform of coordinate products on an adelic vector space

Let `K` be a number field with adele ring `𝔸` and standard character `ψ` (`adeleAddChar K`), let
`V` be a finite-dimensional `K`-vector space with a nondegenerate bilinear form `B`, and let
`V_𝔸 = 𝔸 ⊗[K] V` with the self-dual measure `dx = adeleTensorSelfDualHaar K V` and the base-changed
form `B_𝔸`. The Fourier transform for the pairing `ψ (B_𝔸 (·, ·))` is Mathlib's

`f̂ (y) = VectorFourier.fourierIntegral ψ dx B_𝔸 f y = ∫ ψ (-B_𝔸 x y) f x dx`.

This file computes the transform of a product of functions in the coordinates of a basis.
For a basis `b` of `V` and its `B`-dual basis `c = B.dualBasis hB b`, `B_𝔸 x y = ∑ᵢ xᵢ yᵢ`, where
`xᵢ` are the coordinates of `x` in `c` and `yᵢ` those of `y` in `b`
(`LinearMap.BilinForm.baseChange_eq_sum_dualBasis`). The self-dual measure is the
product of the measures `adeleSelfDualHaar K` in the coordinates of `c`
(`measurePreserving_equivFunHomeomorph_baseChange`), so the transform of `x ↦ ∏ᵢ gᵢ (xᵢ)` is
`y ↦ ∏ᵢ 𝓕_sd gᵢ (yᵢ)`, a product in the coordinates of `b`
(`fourierIntegral_prod_baseChange_dualBasis`).

Fourier inversion on the Schwartz–Bruhat space `S(V_𝔸)`, which contains such products of functions
in `S(𝔸)`, is in
`TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.AdeleTensor.SchwartzBruhat`.

## Main results

* `TauCeti.GlobalNumberFields.fourierIntegral_prod_baseChange_dualBasis`: the transform of a
  product in the coordinates of `B.dualBasis hB b` is the product of the self-dual transforms in the
  coordinates of `b`.

## References

* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, in J. W. S. Cassels and
  A. Fröhlich, eds., *Algebraic Number Theory* (1967), §4.1.
* A. Weil, *Basic Number Theory*, Chapter VII, §2.
-/

public section

noncomputable section

open Module MeasureTheory Measure NumberField
open scoped NumberField.AdeleRing TensorProduct

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]
  {V : Type*} [AddCommGroup V] [Module K V]
  {B : LinearMap.BilinForm K V} {ι : Type*}

variable [FiniteDimensional K V] [TopologicalSpace (𝔸[K] ⊗[K] V)]
  [IsModuleTopology 𝔸[K] (𝔸[K] ⊗[K] V)] [MeasurableSpace (𝔸[K] ⊗[K] V)]
  [BorelSpace (𝔸[K] ⊗[K] V)]

/-- **The transform of a product in coordinates**: for a basis `b` of `V` and its `B`-dual basis
`c`, the transform for `ψ (B_𝔸 (·, ·))` and the self-dual measure of `x ↦ ∏ᵢ gᵢ (xᵢ)`, with `xᵢ` the
coordinates of `x` in `c.baseChange 𝔸[K]` (with vectors `1 ⊗ c i`), is `y ↦ ∏ᵢ 𝓕_sd gᵢ (yᵢ)`, with
`yᵢ` those of `y` in `b.baseChange 𝔸[K]`. No integrability hypothesis is needed. -/
theorem fourierIntegral_prod_baseChange_dualBasis [Fintype ι] [DecidableEq ι]
    (hB : B.Nondegenerate) (b : Basis ι K V) (g : ι → 𝔸[K] → ℂ) (y : 𝔸[K] ⊗[K] V) :
    VectorFourier.fourierIntegral (adeleAddChar K) (adeleTensorSelfDualHaar K V)
        (B.baseChange 𝔸[K])
        (fun x ↦ ∏ i, g i (((B.dualBasis hB b).baseChange 𝔸[K]).equivFun x i)) y =
      ∏ i, adeleSelfDualFourier K (g i) ((b.baseChange 𝔸[K]).equivFun y i) := by
  set c := B.dualBasis hB b
  have h := (measurePreserving_equivFunHomeomorph_baseChange c).integral_comp'
    fun t ↦ ∏ i, adeleAddChar K (-(t i * (b.baseChange 𝔸[K]).equivFun y i)) • g i (t i)
  rw [integral_fintype_prod_eq_prod
    (fun i s ↦ adeleAddChar K (-(s * (b.baseChange 𝔸[K]).equivFun y i)) • g i s)] at h
  simp only [adeleSelfDualFourier_apply, ← h, Homeomorph.toMeasurableEquiv_coe,
    TauCeti.ModuleTopology.equivFunHomeomorph_apply]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [LinearMap.BilinForm.baseChange_eq_sum_dualBasis hB b, ← Finset.sum_neg_distrib,
    AddChar.map_sum_eq_prod, Circle.smul_def, smul_eq_mul, c]
  rw [Finset.prod_mul_distrib]
  exact congrArg (· * _) (map_prod Circle.coeHom _ _)

end TauCeti.GlobalNumberFields
