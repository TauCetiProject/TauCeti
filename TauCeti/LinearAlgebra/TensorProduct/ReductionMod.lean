/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Regular.SMul
public import Mathlib.LinearAlgebra.TensorProduct.Map
import TauCeti.LinearAlgebra.TensorProduct.Torsion
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# Reductions modulo a scalar and tensor products

A reduction modulo `a` is a surjective linear map `f : M → M'` whose kernel is `a M`
(`TauCeti.IsSMulReductionMod`). Tensor products are right exact, so tensoring a reduction with a
module `N` on the left gives a reduction modulo `a` again, and tensoring on the right with a module
killed by `a` gives an isomorphism, since `a M ⊗ N` maps to zero in `M ⊗ N`. Combining the two,
the tensor product of two reductions modulo `a` is again one.

* `TauCeti.IsSMulReductionMod.exact_smul_id`: the exactness of `a • id` and `f`.
* `TauCeti.IsSMulReductionMod.rTensor_bijective`: `f ⊗ N` is bijective when `a` kills `N`.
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

/-- A reduction modulo `a` is exact after multiplication by `a` as a linear map. -/
theorem IsSMulReductionMod.exact_smul_id {a : S} {f : M →ₗ[S] M'} (h : IsSMulReductionMod a f) :
    Function.Exact (a • (LinearMap.id : M →ₗ[S] M)) f := fun x ↦ by
  simpa only [Set.mem_range, LinearMap.smul_apply, LinearMap.id_apply] using
    ((isSMulReductionMod_iff a f).1 h).2 x

/-- Tensoring a reduction with a module killed by its modulus gives an isomorphism. -/
theorem IsSMulReductionMod.rTensor_bijective {a : S} {f : M →ₗ[S] M'}
    (h : IsSMulReductionMod a f) (hN : ∀ x : N, a • x = 0) :
    Function.Bijective (f.rTensor N) := by
  have hs := ((isSMulReductionMod_iff a f).1 h).1
  have hr := _root_.rTensor_exact N h.exact_smul_id hs
  rw [LinearMap.rTensor_smul, LinearMap.rTensor_id] at hr
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, rTensor_surjective N hs⟩
  obtain ⟨y, rfl⟩ := (hr x).1 hx
  exact isTorsionBy_tensorProduct_right (R := S) (M := M) (S := S) (fun {x} ↦ hN x) (x := y)

/-- Tensoring a reduction with a module gives a reduction with the same modulus. -/
theorem IsSMulReductionMod.lTensor {a : S} {f : M →ₗ[S] M'}
    (h : IsSMulReductionMod a f) :
    IsSMulReductionMod a (f.lTensor N) := by
  have hs := ((isSMulReductionMod_iff a f).1 h).1
  refine (isSMulReductionMod_iff a _).2 ⟨lTensor_surjective N hs, fun x ↦ ?_⟩
  simpa only [Set.mem_range, LinearMap.lTensor_smul, LinearMap.lTensor_id, LinearMap.smul_apply,
    LinearMap.id_apply] using _root_.lTensor_exact N h.exact_smul_id hs x

/-- The tensor product of two reductions modulo `a` is a reduction modulo `a`. -/
theorem IsSMulReductionMod.tensorMap {N' : Type*} [AddCommGroup N'] [Module S N'] {a : S}
    {f : M →ₗ[S] M'} {g : N →ₗ[S] N'} (hf : IsSMulReductionMod a f)
    (hg : IsSMulReductionMod a g) :
    IsSMulReductionMod a (TensorProduct.map f g) := by
  obtain ⟨hgs, hge⟩ := (isSMulReductionMod_iff a g).1 hg
  -- the target of `g` is killed by `a`, so tensoring `f` with it is bijective
  have hN' (y : N') : a • y = 0 := by
    obtain ⟨x, rfl⟩ := hgs y
    rw [← map_smul]
    exact (hge _).2 ⟨x, rfl⟩
  have hb := hf.rTensor_bijective hN'
  obtain ⟨hls, hle⟩ := (isSMulReductionMod_iff a _).1 (hg.lTensor (N := M))
  rw [← LinearMap.rTensor_comp_lTensor]
  refine (isSMulReductionMod_iff a _).2 ⟨hb.surjective.comp hls, fun x ↦ ?_⟩
  rw [LinearMap.coe_comp, Function.comp_apply, map_eq_zero_iff _ hb.injective]
  exact hle x

end TauCeti
