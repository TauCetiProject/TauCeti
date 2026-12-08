/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Units.Opposite
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.LinearAlgebra.Prod
import Mathlib.Algebra.Ring.GeomSum

/-!
# Module endomorphisms

Supplements to `Mathlib.Algebra.Module.LinearMap.End`.

## Main results

* `DistribSMul.coe_toLinearMap`: the linear map `DistribSMul.toLinearMap R M s` is, as a
  function, multiplication by `s`.
* `DistribSMul.toLinearMap_prod`: the scalar action on `M × N` is the product of the scalar
  actions on `M` and `N`.
* `LinearEquiv.isUnit_apply_one`: a linear automorphism of the free module `A` of rank one sends
  `1` to a unit.
* `Module.End.sub_one_bijective_of_pow_sub_one_bijective`: bijectivity of `T ^ n - 1`
  implies bijectivity of `T - 1`.
-/

public section

namespace DistribSMul

variable (R M : Type*) {S : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  [DistribSMul S M] [SMulCommClass S R M]

/-- As a function, `DistribSMul.toLinearMap R M s` is multiplication by `s`. This is the
unapplied form of `DistribSMul.toLinearMap_apply`. -/
theorem coe_toLinearMap (s : S) : ⇑(toLinearMap R M s) = fun m : M ↦ s • m :=
  funext (toLinearMap_apply R M s)

/-- The scalar action on a product is the product of the scalar actions on the factors. -/
theorem toLinearMap_prod {N : Type*} [AddCommMonoid N] [Module R N] [DistribSMul S N]
    [SMulCommClass S R N] (s : S) :
    toLinearMap R (M × N) s = (toLinearMap R M s).prodMap (toLinearMap R N s) :=
  LinearMap.ext fun _ ↦ Prod.smul_def _ _

end DistribSMul

namespace LinearEquiv

variable {A : Type*} [Semiring A]

/-- A linear automorphism of the free module `A` of rank one sends `1` to a unit. -/
theorem isUnit_apply_one (φ : A ≃ₗ[A] A) : IsUnit (φ 1) :=
  -- `Module.End A A ≃+* Aᵐᵒᵖ` sends an endomorphism to its value at `1`.
  (((Module.End.isUnit_iff φ.toLinearMap).2 φ.bijective).map (RingEquiv.moduleEndSelf A).symm).unop

end LinearEquiv

/-- If subtracting the identity from a power of an endomorphism gives a bijection, then
subtracting the identity from the endomorphism also gives a bijection. -/
theorem Module.End.sub_one_bijective_of_pow_sub_one_bijective
    {R V : Type*} [Semiring R] [AddCommGroup V] [Module R V]
    (T : Module.End R V) {r : ℕ} (h : Function.Bijective ⇑(T ^ r - 1)) :
    Function.Bijective ⇑(T - 1) := by
  constructor
  · intro x y hxy
    apply h.1
    rw [← geom_sum_mul T r]
    exact congrArg (fun z ↦ (∑ i ∈ Finset.range r, T ^ i) z) hxy
  · intro y
    obtain ⟨x, hx⟩ := h.2 y
    rw [← mul_geom_sum T r] at hx
    exact ⟨(∑ i ∈ Finset.range r, T ^ i) x, hx⟩
