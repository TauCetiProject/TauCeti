/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.BaseChange

/-!
# `dualTensorHom` into a total fraction ring

Let `K` be the total fraction ring of a commutative ring `R`. For an arbitrary `R`-module `M`, a
linear map `M → K` in the range of `dualTensorHom : Dual R M ⊗ K → (M →ₗ[R] K)` comes from only
one tensor.

## Main results

* `dualTensorHom_injective_of_isFractionRing`: `dualTensorHom : Dual R M ⊗ K → (M →ₗ[R] K)` is
  injective.
-/

public section

open scoped TensorProduct

/-- **`dualTensorHom` into a total fraction ring is injective**: for an arbitrary module `M` over
`R` and the total fraction ring `K` of `R`, the map `Dual R M ⊗[R] K → (M →ₗ[R] K)` is injective.
For instance `Hom(A, ℤ) ⊗ ℚ` embeds in `Hom(A, ℚ)` for every abelian group `A`. When `R` is a
principal ideal domain and `M` is finitely generated the map is bijective
(`TauCeti.dualTensorHom_bijective_of_isTorsionFree`). -/
theorem dualTensorHom_injective_of_isFractionRing (R M K : Type*) [CommRing R] [AddCommMonoid M]
    [Module R M] [CommRing K] [Algebra R K] [IsFractionRing R K] :
    Function.Injective (dualTensorHom R M K) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  let e := TensorProduct.comm R (Module.Dual R M) K
  -- Clear denominators: `s • x = f ⊗ 1` with `s` a nonzero divisor of `R`.
  obtain ⟨⟨f, s⟩, hs⟩ := IsLocalizedModule.surj (nonZeroDivisors R)
    (TensorProduct.mk R K (Module.Dual R M) 1) (e x)
  have hs' : s.val • x = f ⊗ₜ[R] (1 : K) := e.injective ((map_smul e s.val x).trans hs)
  have hf : f = 0 := LinearMap.ext fun m ↦ IsFractionRing.injective R K <| by
    have h := LinearMap.congr_fun (congrArg (dualTensorHom R M K) hs') m
    rw [map_smul, hx, dualTensorHom_apply, Algebra.smul_def, mul_one] at h
    simpa using h.symm
  rw [hf, TensorProduct.zero_tmul] at hs'
  exact e.injective (IsLocalizedModule.smul_injective
    (TensorProduct.mk R K (Module.Dual R M) 1) s
      ((map_smul e s.val x).symm.trans (by rw [hs']; simp)))
