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
the scalars from `R` and with the elements of a set generating `A`.

If every element of an algebra `A` is a scalar, a linear map `f` on `A` is determined by `f 1`. So a
multiplication that fixes `f 1` fixes all values of `f`.

## Main results

* `Subalgebra.coe_linearMapRestrict_apply`: the value of the restriction of a linear map to an
  invariant subalgebra.
* `AddMonoidHom.map_smul_of_adjoin_eq_top`: an additive map which commutes with the scalars and with
  generators of an algebra commutes with the whole algebra.
* `LinearMap.apply_mul_eq_of_bot_eq_top`: if `⊥ = ⊤` in `A` and `f 1 * b = f 1`, then
  `f a * b = f a` for all `a`.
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

/-- Let `f` be an `R`-linear map from an algebra `A` in which every element is a scalar to `M`,
where `M` has a product with `(r • x) * y = r • (x * y)`. If `f 1 * b = f 1`, then `f a * b = f a`
for all `a`. -/
theorem LinearMap.apply_mul_eq_of_bot_eq_top {R A M : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] [AddCommMonoid M] [Mul M] [Module R M] [IsScalarTower R M M]
    (h : (⊥ : Subalgebra R A) = ⊤) (f : A →ₗ[R] M) {b : M} (hb : f 1 * b = f 1) (a : A) :
    f a * b = f a := by
  obtain ⟨r, rfl⟩ := Algebra.mem_bot.1 (h ▸ Algebra.mem_top : a ∈ (⊥ : Subalgebra R A))
  rw [Algebra.algebraMap_eq_smul_one, map_smul, smul_mul_assoc, hb]

namespace Subalgebra

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]

/-- Restricting a linear map to an invariant subalgebra preserves its ambient value. -/
@[simp]
theorem coe_linearMapRestrict_apply (T : Subalgebra R A) (f : A →ₗ[R] A)
    (hf : ∀ a ∈ T, f a ∈ T) (a : T) :
    ((f.restrict (p := T.toSubmodule) (q := T.toSubmodule) hf a : T) : A) = f a :=
  LinearMap.coe_restrict_apply (f := f) (p := T.toSubmodule) (q := T.toSubmodule) hf a

end Subalgebra
