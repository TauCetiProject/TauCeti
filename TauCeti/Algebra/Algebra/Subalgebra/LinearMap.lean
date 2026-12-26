/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/-!
# Linear maps and subalgebras

A linear map preserving a subalgebra restricts to its underlying submodule.
The coercion formula identifies its value with the ambient linear map.

An additive map between modules over an `R`-algebra `A` is `A`-linear as soon as it commutes with
the scalars from `R` and with the elements of a set generating `A`. Likewise a unital linear map
between algebras is multiplicative as soon as it respects products whose left factor is a generator.

## Main results

* `Subalgebra.coe_linearMapRestrict_apply`: the value of the restriction of a linear map to an
  invariant subalgebra.
* `AddMonoidHom.map_smul_of_adjoin_eq_top`: an additive map which commutes with the scalars and with
  generators of an algebra commutes with the whole algebra.
* `LinearMap.map_mul_of_adjoin_eq_top`: a unital linear map which respects multiplication by
  generators of an algebra is multiplicative.
-/

public section

/-- An additive map between modules over an `R`-algebra `A` commutes with the action of `A` if it
commutes with the action of the image of `R` and of a set generating `A` as an algebra. -/
theorem AddMonoidHom.map_smul_of_adjoin_eq_top {R A M N : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] [AddCommMonoid M] [Module A M] [AddCommMonoid N] [Module A N] (f : M →+ N)
    {s : Set A} (hs : Algebra.adjoin R s = ⊤)
    (hR : ∀ (r : R) x, f (algebraMap R A r • x) = algebraMap R A r • f x)
    (hf : ∀ a ∈ s, ∀ x, f (a • x) = a • f x) (a : A) (x : M) : f (a • x) = a • f x := by
  induction (hs ▸ Algebra.mem_top : a ∈ Algebra.adjoin R s) using
    Algebra.adjoin_induction generalizing x with
  | mem a ha => exact hf a ha x
  | algebraMap r => exact hR r x
  | add a b _ _ ha hb => simp only [add_smul, map_add, ha, hb]
  | mul a b _ _ ha hb => simp only [mul_smul, ha, hb]

/-- A unital linear map between `R`-algebras is multiplicative if it respects the products whose
left factor lies in a set generating the source as an algebra. -/
theorem LinearMap.map_mul_of_adjoin_eq_top {R A B : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] [Semiring B] [Algebra R B] (f : A →ₗ[R] B) {s : Set A}
    (hs : Algebra.adjoin R s = ⊤) (h1 : f 1 = 1) (hf : ∀ a ∈ s, ∀ x, f (a * x) = f a * f x)
    (x y : A) : f (x * y) = f x * f y := by
  induction (hs ▸ Algebra.mem_top : x ∈ Algebra.adjoin R s) using
    Algebra.adjoin_induction generalizing y with
  | mem a ha => exact hf a ha y
  | algebraMap r =>
    simp only [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, map_smul, h1]
  | add a b _ _ ha hb => simp only [add_mul, map_add, ha, hb]
  | mul a b _ _ ha hb => simp only [mul_assoc, ha, hb]

namespace Subalgebra

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]

/-- Restricting a linear map to an invariant subalgebra preserves its ambient value. -/
@[simp]
theorem coe_linearMapRestrict_apply (T : Subalgebra R A) (f : A →ₗ[R] A)
    (hf : ∀ a ∈ T, f a ∈ T) (a : T) :
    ((f.restrict (p := T.toSubmodule) (q := T.toSubmodule) hf a : T) : A) = f a :=
  LinearMap.coe_restrict_apply (f := f) (p := T.toSubmodule) (q := T.toSubmodule) hf a

end Subalgebra
