/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SymmetricPower.Lift

/-!
# Splitting one factor off a linear map on a symmetric power

A linear map `f : Symᵏ⁺¹ M → P` becomes, after one of its arguments is fixed, a linear map on
`Symᵏ M`. This file defines the resulting linear map
`SymmetricPower.curryLeft : (Symᵏ⁺¹ M → P) → M → (Symᵏ M → P)`, which sends `f` and `m` to
`s ↦ f (m s)`. For `P = R` it is the action of `M` by contraction on the duals of the symmetric
powers. These duals play the role of the divided powers of the dual module.

## Main definitions

* `SymmetricPower.curryLeft`: the linear map `f ↦ m ↦ (s ↦ f (m s))`.

## Main results

* `SymmetricPower.map_consMul`: multiplication by one more factor is natural in the module.
* `SymmetricPower.curryLeft_comm`: splitting off two factors does not depend on their order.
* `SymmetricPower.curryLeft_comp_map`: naturality in the module.
-/

public section

open scoped TensorProduct

namespace SymmetricPower

variable {R M N P : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R P]

/-- Multiplication of a symmetric tensor by one more factor is natural in the module. -/
@[simp]
theorem map_consMul (g : M →ₗ[R] N) (k : ℕ) (m : M) (x : Sym[R]^k M) :
    map g (consMul R M k m x) = consMul R N k (g m) (map g x) := by
  suffices h : map g ∘ₗ consMul R M k m = consMul R N k (g m) ∘ₗ map g from LinearMap.congr_fun h x
  refine SymmetricPower.ext fun v ↦ ?_
  simp only [LinearMap.comp_apply, consMul_tprod, map_tprod]
  congr 1
  funext i
  cases i using Fin.cases <;> simp

/-- Splitting one factor off a linear map on a symmetric power: `curryLeft k f m` is the linear map
`s ↦ f (m s)` on `Symᵏ M`. -/
noncomputable def curryLeft (k : ℕ) :
    (Sym[R]^(k + 1)M →ₗ[R] P) →ₗ[R] M →ₗ[R] Sym[R]^k M →ₗ[R] P where
  toFun f := (consMul R M k).compr₂ f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem curryLeft_apply (k : ℕ) (f : Sym[R]^(k + 1)M →ₗ[R] P) (m : M) (x : Sym[R]^k M) :
    curryLeft k f m x = f (consMul R M k m x) :=
  (rfl)

/-- Splitting off two factors does not depend on their order. -/
theorem curryLeft_comm (k : ℕ) (f : Sym[R]^(k + 2)M →ₗ[R] P) (m m' : M) :
    curryLeft k (curryLeft (k + 1) f m) m' = curryLeft k (curryLeft (k + 1) f m') m :=
  LinearMap.ext fun x ↦ by simp [consMul_comm k m m' x]

/-- Splitting off a factor is natural in the module. -/
theorem curryLeft_comp_map (k : ℕ) (f : Sym[R]^(k + 1)N →ₗ[R] P) (g : M →ₗ[R] N) (m : M) :
    curryLeft k (f ∘ₗ map g) m = curryLeft k f (g m) ∘ₗ map g :=
  LinearMap.ext fun x ↦ by simp

end SymmetricPower
