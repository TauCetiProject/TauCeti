/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.LinearAlgebra.TensorProduct.Tower
import TauCeti.LinearAlgebra.AffineSpace.AffineMap

/-!
# Base change of affine maps between modules

An affine map `f : M → N` between modules over a commutative ring `R` is `x ↦ f₀ x + f 0` with `f₀`
linear. For a commutative `R`-algebra `S`, its base change is the affine map `S ⊗ M → S ⊗ N` with
linear part `S ⊗ f₀` and value `1 ⊗ f 0` at `0`. It extends `f` along `x ↦ 1 ⊗ x`.

For instance, an affine automorphism of a lattice extends to its rational vector space.

## Main definitions

* `AffineMap.baseChange`: the base change of an affine map.

## Main results

* `AffineMap.baseChange_one_tmul`: the base change extends the given map.
* `AffineMap.baseChange_comp`, `AffineMap.baseChange_id`: functoriality.
* `AffineMap.baseChange_constVAdd`: the base change of a translation.
-/

public section

open TensorProduct

namespace AffineMap

variable {R M N Q : Type*} (S : Type*) [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup Q] [Module R Q]

/-- **The base change** `S ⊗ M → S ⊗ N` of an affine map `f : M → N` between `R`-modules: the affine
map with linear part `S ⊗ f₀` and value `1 ⊗ f 0` at `0`. -/
noncomputable def baseChange (f : M →ᵃ[R] N) : S ⊗[R] M →ᵃ[S] S ⊗[R] N :=
  (f.linear.baseChange S).toAffineMap + const S _ (1 ⊗ₜ f 0)

/-- The base change is `S ⊗ f₀` followed by the translation by `1 ⊗ f 0`. -/
theorem baseChange_apply (f : M →ᵃ[R] N) (y : S ⊗[R] M) :
    f.baseChange S y = f.linear.baseChange S y + 1 ⊗ₜ f 0 := (rfl)

/-- The linear part of the base change is the base change of the linear part. -/
@[simp]
theorem linear_baseChange (f : M →ᵃ[R] N) : (f.baseChange S).linear = f.linear.baseChange S := by
  simp [baseChange]

/-- The base change of `f` extends `f`. -/
@[simp]
theorem baseChange_one_tmul (f : M →ᵃ[R] N) (x : M) : f.baseChange S (1 ⊗ₜ x) = 1 ⊗ₜ f x := by
  rw [baseChange_apply, LinearMap.baseChange_tmul, ← tmul_add, ← f.apply_eq_linear_add_apply_zero]

/-- Base change respects composition. -/
theorem baseChange_comp (f : N →ᵃ[R] Q) (g : M →ᵃ[R] N) :
    (f.comp g).baseChange S = (f.baseChange S).comp (g.baseChange S) := by
  ext y
  rw [comp_apply, baseChange_apply, baseChange_apply, baseChange_apply, comp_linear,
    LinearMap.baseChange_comp, LinearMap.comp_apply, map_add, LinearMap.baseChange_tmul, add_assoc,
    ← tmul_add, ← f.apply_eq_linear_add_apply_zero, comp_apply]

/-- The base change of the identity is the identity. -/
@[simp]
theorem baseChange_id : (AffineMap.id R M).baseChange S = AffineMap.id S (S ⊗[R] M) := by
  ext y
  simp [baseChange_apply]

/-- The base change of the translation by `x` is the translation by `1 ⊗ x`. -/
@[simp]
theorem baseChange_constVAdd (x : M) (y : S ⊗[R] M) :
    (AffineEquiv.constVAdd R M x).toAffineMap.baseChange S y = 1 ⊗ₜ x + y := by
  simp [baseChange_apply, add_comm]

end AffineMap
