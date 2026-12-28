/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Regular.SMul
public import Mathlib.LinearAlgebra.TensorProduct.Map
import TauCeti.LinearAlgebra.TensorProduct.Quotient

/-!
# Reductions modulo a scalar and tensor products

A reduction modulo `a` is a surjective linear map `f : M → M'` whose kernel is `a M`
(`TauCeti.IsSMulReductionMod`). Tensoring a reduction with a module `N` on the left gives a
reduction modulo `a` again (`LinearMap.exact_smul_lTensor`), and tensoring on the right with a
module killed by `a` gives an isomorphism (`LinearMap.rTensor_bijective_of_exact_smul`). Combining
the two, the tensor product of two reductions modulo `a` is again one.

* `TauCeti.IsSMulReductionMod.lTensor`: `N ⊗ f` is a reduction modulo `a`.
* `TauCeti.IsSMulReductionMod.tensorMap`: the tensor product of two reductions modulo `a` is a
  reduction modulo `a`.

## Provenance

Adapted from `New.Variety.exists_isReductionMod_tensor_wittOfMaxIdeal` in
`src/Lib/PadicComparison/Primitive/PeriodCoefficients.lean` of
`leanprover-community/riemann-hypothesis` at `bc0e48a9c6` (Apache 2.0, descended from
`lsernau/grh-lean`).
-/

public section

open TensorProduct LinearMap

namespace TauCeti

variable {S M M' N : Type*} [CommRing S] [AddCommGroup M] [AddCommGroup M']
  [AddCommGroup N] [Module S M] [Module S M'] [Module S N]

/-- Tensoring a reduction with a module gives a reduction with the same modulus. -/
theorem IsSMulReductionMod.lTensor {a : S} {f : M →ₗ[S] M'}
    (h : IsSMulReductionMod a f) :
    IsSMulReductionMod a (f.lTensor N) := by
  obtain ⟨hs, he⟩ := (isSMulReductionMod_iff a f).1 h
  exact (isSMulReductionMod_iff a _).2
    ⟨LinearMap.lTensor_surjective N hs, f.exact_smul_lTensor N he hs⟩

/-- The tensor product of two reductions modulo `a` is a reduction modulo `a`. -/
theorem IsSMulReductionMod.tensorMap {N' : Type*} [AddCommGroup N'] [Module S N'] {a : S}
    {f : M →ₗ[S] M'} {g : N →ₗ[S] N'} (hf : IsSMulReductionMod a f)
    (hg : IsSMulReductionMod a g) :
    IsSMulReductionMod a (TensorProduct.map f g) := by
  obtain ⟨hfs, hfe⟩ := (isSMulReductionMod_iff a f).1 hf
  obtain ⟨hgs, hge⟩ := (isSMulReductionMod_iff a g).1 hg
  -- the target of `g` is killed by `a`, so tensoring `f` with it is bijective
  have hN' (y : N') : a • y = 0 := by
    obtain ⟨x, rfl⟩ := hgs y
    rw [← map_smul]
    exact (hge _).2 ⟨x, rfl⟩
  have hb := LinearMap.rTensor_bijective_of_exact_smul hfe hfs hN'
  obtain ⟨hls, hle⟩ := (isSMulReductionMod_iff a _).1 (hg.lTensor (N := M))
  rw [← LinearMap.rTensor_comp_lTensor]
  refine (isSMulReductionMod_iff a _).2 ⟨hb.surjective.comp hls, fun x ↦ ?_⟩
  rw [LinearMap.coe_comp, Function.comp_apply, map_eq_zero_iff _ hb.injective]
  exact hle x

end TauCeti
