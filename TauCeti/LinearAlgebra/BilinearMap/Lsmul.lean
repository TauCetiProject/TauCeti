/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearMap

/-!
# Left scalar multiplication as a linear endomorphism

Supplements `Mathlib.LinearAlgebra.BilinearMap` with composition and integer-action identities
for `LinearMap.lsmul`:

* `LinearMap.lsmul_mul`: `LinearMap.lsmul R M (r * s)` is the composite of `LinearMap.lsmul R M r`
  and `LinearMap.lsmul R M s`.
* `LinearMap.coe_lsmul_intCast` and `LinearMap.coe_lsmul_int`: as a function on an additive
  commutative group with an `R`-module structure, `LinearMap.lsmul R M (k : R)` (and in particular
  `LinearMap.lsmul ℤ M k`) agrees with the group `ℤ`-action `fun x ↦ k • x`.
-/

public section

namespace LinearMap

/-- Scalar multiplication by a product `r * s` is the composition of scalar multiplications by
`r` and `s`. -/
theorem lsmul_mul {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] (r s : R) :
    LinearMap.lsmul R M (r * s) = LinearMap.lsmul R M r ∘ₗ LinearMap.lsmul R M s := by
  ext x
  simp only [LinearMap.comp_apply, LinearMap.lsmul_apply, mul_smul]

/-- As a function on an additive commutative group with an `R`-module structure,
`LinearMap.lsmul R M (k : R)` agrees with the group `ℤ`-action `fun x ↦ k • x`. -/
@[simp]
theorem coe_lsmul_intCast {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (k : ℤ) :
    ⇑(LinearMap.lsmul R M (k : R)) = fun x : M ↦ k • x := by
  ext x
  rw [LinearMap.lsmul_apply, Int.cast_smul_eq_zsmul]

/-- As a function on an additive commutative group with a `ℤ`-module structure,
`LinearMap.lsmul ℤ M k` agrees with the group `ℤ`-action `fun x ↦ k • x`. -/
@[simp]
theorem coe_lsmul_int {M : Type*} [AddCommGroup M] [Module ℤ M] (k : ℤ) :
    ⇑(LinearMap.lsmul ℤ M k) = fun x : M ↦ k • x := by
  simpa using coe_lsmul_intCast (R := ℤ) k

end LinearMap
