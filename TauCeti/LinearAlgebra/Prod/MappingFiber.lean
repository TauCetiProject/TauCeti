/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Prod

/-!
# Mapping fiber differential in product coordinates

Using `LinearMap.prod` and `LinearMap.coprod`, `LinearMap.mappingCoconeD` gives the
degreewise map on the product coordinates of a mapping fibre, with the negative sign
on the differential of the shifted summand. It does not construct the cochain complex.
-/

public section

namespace LinearMap

variable {R A ANext BPrev B : Type*} [Semiring R]
  [AddCommMonoid A] [AddCommMonoid ANext] [AddCommMonoid BPrev] [AddCommGroup B]
  [Module R A] [Module R ANext] [Module R BPrev] [Module R B]

/-- The degreewise mapping fibre map `(a, b) ↦ (dA a, f a - dB b)`.
Here `BPrev` is the preceding degree of the target cochain complex. -/
def mappingCoconeD (dA : A →ₗ[R] ANext) (dB : BPrev →ₗ[R] B)
    (f : A →ₗ[R] B) : A × BPrev →ₗ[R] ANext × B :=
  (dA.comp (LinearMap.fst R A BPrev)).prod (f.coprod (-dB))

variable (dA : A →ₗ[R] ANext) (dB : BPrev →ₗ[R] B) (f : A →ₗ[R] B)

/-- The two components of the degreewise mapping fibre map in product coordinates. -/
@[simp]
theorem mappingCoconeD_apply (x : A × BPrev) :
    mappingCoconeD dA dB f x = (dA x.1, f x.1 - dB x.2) := by
  rw [mappingCoconeD]
  simp only [LinearMap.coe_prod, Function.prod_apply, LinearMap.comp_apply, LinearMap.fst_apply,
    LinearMap.coprod_apply, LinearMap.neg_apply, sub_eq_add_neg]

/-- The mapping fibre map vanishes precisely when the first coordinate is closed
and the image of the first coordinate is the differential of the second. -/
@[simp↓]
theorem mappingCoconeD_eq_zero_iff (x : A × BPrev) :
    mappingCoconeD dA dB f x = 0 ↔ dA x.1 = 0 ∧ f x.1 = dB x.2 := by
  rw [mappingCoconeD_apply, Prod.mk_eq_zero, sub_eq_zero]

end LinearMap
