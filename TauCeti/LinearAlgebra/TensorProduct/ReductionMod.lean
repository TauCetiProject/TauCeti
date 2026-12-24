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
killed by `a` gives an isomorphism, since `a M ⊗ N` maps to zero in `M ⊗ N`.

* `TauCeti.IsSMulReductionMod.rTensor_bijective`: `f ⊗ N` is bijective when `a` kills `N`.
* `TauCeti.IsSMulReductionMod.lTensor`: `N ⊗ f` is a reduction modulo `a`.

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

/-- Tensoring a reduction with a module killed by its modulus gives an isomorphism. -/
theorem IsSMulReductionMod.rTensor_bijective {a : S} {f : M →ₗ[S] M'}
    (h : IsSMulReductionMod a f) (hN : ∀ x : N, a • x = 0) :
    Function.Bijective (f.rTensor N) := by
  obtain ⟨hs, h_exact⟩ := (isSMulReductionMod_iff a f).1 h
  have he : Function.Exact (a • (LinearMap.id : M →ₗ[S] M)) f := by
    change Function.Exact (fun x : M ↦ a • x) (⇑f)
    exact h_exact
  have hr := _root_.rTensor_exact N he hs
  rw [LinearMap.rTensor_smul, LinearMap.rTensor_id] at hr
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, rTensor_surjective N hs⟩
  obtain ⟨y, rfl⟩ := (hr x).1 hx
  exact isTorsionBy_tensorProduct_right (R := S) (M := M) (S := S) (fun {x} ↦ hN x) (x := y)

/-- Tensoring a reduction with a module gives a reduction with the same modulus. -/
theorem IsSMulReductionMod.lTensor {a : S} {f : M →ₗ[S] M'}
    (h : IsSMulReductionMod a f) :
    IsSMulReductionMod a (f.lTensor N) := by
  obtain ⟨hs, h_exact⟩ := (isSMulReductionMod_iff a f).1 h
  have he : Function.Exact (a • (LinearMap.id : M →ₗ[S] M)) f := by
    change Function.Exact (fun x : M ↦ a • x) (⇑f)
    exact h_exact
  refine (isSMulReductionMod_iff a _).2 ⟨lTensor_surjective N hs, ?_⟩
  have h := _root_.lTensor_exact N he hs
  rw [LinearMap.lTensor_smul, LinearMap.lTensor_id] at h
  exact h

end TauCeti
