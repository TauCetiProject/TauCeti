/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.Basic

/-!
# Splitting by left multiplication; injectivity from a composite

In a (not necessarily associative) ring `A`, left multiplication by `a` and by `1 - a` add up
to the identity (`LinearMap.mulLeft_add_mulLeft_one_sub`). Hence a composite `f ∘ g` through `A`
splits as `f ∘ a ∘ g + f ∘ (1 - a) ∘ g`
(`LinearMap.comp_eq_comp_mulLeft_comp_add_comp_mulLeft_one_sub_comp`).
With `a` a cutoff function, this splits a composition of operators into a part near the support
of the cutoff and a part away from it.

An endomorphism `J` with `J² = -1` is injective, with left inverse `-J`
(`LinearMap.injective_of_comp_eq_neg_id`). More generally, a linear map `f` with `g ∘ f = a • id`
is injective if `a` acts injectively on the source (`LinearMap.injective_of_comp_eq_smul_id`), for
instance if `a ≠ 0` and the source is torsion-free.
-/

public section

namespace LinearMap

section MulLeft

variable {R A M N : Type*} [Semiring R] [NonAssocRing A] [Module R A] [SMulCommClass R A A]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

/-- Left multiplication by `a` and by `1 - a` add up to the identity. -/
theorem mulLeft_add_mulLeft_one_sub (a : A) :
    mulLeft R a + mulLeft R (1 - a) = LinearMap.id := by
  ext b
  simp [sub_mul]

/-- **Splitting a composite by left multiplication.** For linear maps `f : A → N`, `g : M → A`
and `a : A`, `f ∘ g = f ∘ a ∘ g + f ∘ (1 - a) ∘ g`. -/
theorem comp_eq_comp_mulLeft_comp_add_comp_mulLeft_one_sub_comp (f : A →ₗ[R] N)
    (g : M →ₗ[R] A) (a : A) :
    f ∘ₗ g = f ∘ₗ mulLeft R a ∘ₗ g + f ∘ₗ mulLeft R (1 - a) ∘ₗ g := by
  rw [← comp_add, ← add_comp, mulLeft_add_mulLeft_one_sub, id_comp]

end MulLeft

/-- A linear map with a left inverse up to a scalar `a` is injective if `a` acts injectively on the
source, for instance if `a` is a nonzero element of a domain and the source is torsion-free. -/
theorem injective_of_comp_eq_smul_id {R S M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] [Monoid S] [DistribMulAction S M] [SMulCommClass R S M]
    {f : M →ₗ[R] N} {g : N →ₗ[R] M} {a : S} (ha : IsSMulRegular M a)
    (h : g ∘ₗ f = a • LinearMap.id) : Function.Injective f :=
  fun x y hxy ↦ ha <| by
    simpa only [← comp_apply, h, LinearMap.smul_apply, id_apply] using congrArg g hxy

variable {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]

/-- If `J² = -1`, then `J` is injective, with left inverse `-J`. -/
theorem injective_of_comp_eq_neg_id {J : E →ₗ[R] E} (hJ : J.comp J = -LinearMap.id) :
    Function.Injective J :=
  injective_of_comp_eq_id J (-J) (by rw [neg_comp, hJ, neg_neg])

end LinearMap
