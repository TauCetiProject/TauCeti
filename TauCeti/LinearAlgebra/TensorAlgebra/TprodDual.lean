/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.PiTensorProduct.Dual
public import TauCeti.LinearAlgebra.TensorAlgebra.Basic
public import TauCeti.LinearAlgebra.TensorAlgebra.Projection

/-!
# Functionals on the tensor algebra from families of functionals

A family `φ : Fin n → Module.Dual R M` of functionals gives a functional
`TensorAlgebra.tprodDual φ` on the tensor algebra. It evaluates the degree-`n` component by
`φ 0 ⊗ ⋯ ⊗ φ (n - 1)` and vanishes on the other components, so on a product of generators

`tprodDual φ (ι (x 0) * ⋯ * ι (x (n - 1))) = φ 0 (x 0) * ⋯ * φ (n - 1) (x (n - 1))`.

Prepending a functional is compatible with left multiplication by a generator
(`TensorAlgebra.tprodDual_cons_ι_mul`). This is the identity which lets products of matrix
coefficients of a comodule be realized as single matrix coefficients of its tensor algebra.
-/

public section

namespace TensorAlgebra

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- The functional on the tensor algebra that is `φ 0 ⊗ ⋯ ⊗ φ (n - 1)` on the degree-`n`
component and vanishes on the components of other degrees. -/
noncomputable def tprodDual {n : ℕ} (φ : Fin n → Module.Dual R M) :
    Module.Dual R (TensorAlgebra R M) :=
  PiTensorProduct.dualDistrib (PiTensorProduct.tprod R φ) ∘ₗ tensorPowerProjection n

/-- On a product of `n` generators, `tprodDual φ` is the product of the values of the `φ i`. -/
@[simp↓]
theorem tprodDual_tprod {n : ℕ} (φ : Fin n → Module.Dual R M) (x : Fin n → M) :
    tprodDual φ (tprod R M n x) = ∏ i, φ i (x i) := by
  rw [tprodDual, LinearMap.comp_apply, tensorPowerProjection_tprod_self,
    PiTensorProduct.dualDistrib_apply]

/-- `tprodDual φ` vanishes on products of generators of length other than that of `φ`. -/
theorem tprodDual_tprod_of_ne {m n : ℕ} (h : m ≠ n) (φ : Fin n → Module.Dual R M)
    (x : Fin m → M) : tprodDual φ (tprod R M m x) = 0 := by
  simp only [tprodDual, LinearMap.comp_apply, tensorPowerProjection_tprod, h, ↓reduceDIte,
    map_zero]

/-- The functional of the empty family is `1` on the unit of the tensor algebra. -/
@[simp]
theorem tprodDual_one (φ : Fin 0 → Module.Dual R M) : tprodDual φ 1 = 1 := by
  have h := tprodDual_tprod φ Fin.elim0
  rwa [tprod_apply, List.ofFn_zero, List.prod_nil, Fin.prod_univ_zero] at h

/-- Prepending a functional `φ₀` to the family matches left multiplication by a generator:
`tprodDual (Fin.cons φ₀ φ) (ι a * t) = φ₀ a * tprodDual φ t` for every tensor `t`. -/
theorem tprodDual_cons_ι_mul {n : ℕ} (φ₀ : Module.Dual R M) (φ : Fin n → Module.Dual R M)
    (a : M) (t : TensorAlgebra R M) :
    tprodDual (Fin.cons φ₀ φ) (ι R a * t) = φ₀ a * tprodDual φ t := by
  -- Both sides are linear in `t`, so it suffices to compare them on products of generators.
  have h : tprodDual (Fin.cons φ₀ φ) ∘ₗ LinearMap.mulLeft R (ι R a) =
      φ₀ a • tprodDual φ := by
    refine linearMap_ext_tprod fun m x ↦ ?_
    rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.smul_apply, smul_eq_mul,
      ← tprod_cons]
    by_cases hm : m = n
    · subst hm
      rw [tprodDual_tprod, tprodDual_tprod, Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
    · rw [tprodDual_tprod_of_ne (by omega), tprodDual_tprod_of_ne hm, mul_zero]
  simpa using LinearMap.congr_fun h t

end TensorAlgebra
