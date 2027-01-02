/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Bilinear
import TauCeti.Algebra.Module.LinearMap.Descend

/-!
# Descending multiplication along a surjective algebra map

Let `φ : A →ₐ[R] B` be a surjective homomorphism of `R`-algebras, and let `c : A` be an element
killing the kernel of `φ`, in the sense that `c * a = 0` whenever `φ a = 0`. Then left
multiplication by `c` descends along `φ`: there is a unique `R`-linear map `ψ : B → A` with
`ψ (φ a) = c * a`. It satisfies `φ (ψ b) = φ c * b`, and, when `A` is commutative, the projection
formula `ψ (φ a * b) = a * ψ b`, so that it is `A`-linear for the module structure on `B` given
by `φ`.

This is the shape of the Gysin pushforwards of Chow rings of matroids along the pullbacks attached
to a flat, where `c` is the class of the flat.

## Implementation notes

The map is `LinearMap.mulLeft R c` descended along `φ` with `LinearMap.descend`. `B` is only
assumed to be a semiring; it is a ring anyway, as the image of `A`. Mathlib's
`LinearMap.liftOfSurjective` would need an `AddCommGroup` structure on `B`, and for the tensor
products of quotient rings to which the construction is applied, the additive group coming from
their `Ring` instance cannot be matched with the additive monoid of the tensor product without
unfolding non-exposed definitions.

## Main definitions

* `AlgHom.liftMulLeft φ hφ c hc`: the linear map `ψ : B →ₗ[R] A` with `ψ (φ a) = c * a`.

## Main results

* `AlgHom.mul_eq_mul_of_apply_eq`: `c * a` only depends on `φ a`.
* `AlgHom.liftMulLeft_apply`: `ψ (φ a) = c * a`, and `AlgHom.eq_liftMulLeft`: this characterizes
  `ψ`.
* `AlgHom.liftMulLeft_one`: `ψ 1 = c`.
* `AlgHom.liftMulLeft_map_mul`: the projection formula `ψ (φ a * b) = a * ψ b` for commutative
  `A`.
* `AlgHom.apply_liftMulLeft`: `φ (ψ b) = φ c * b`.
-/

public section

namespace AlgHom

variable {R A B : Type*} [CommSemiring R] [Ring A] [Semiring B] [Algebra R A] [Algebra R B]
  (φ : A →ₐ[R] B) (hφ : Function.Surjective φ) (c : A) (hc : ∀ a, φ a = 0 → c * a = 0)

include hc in
/-- If `c` kills the kernel of `φ`, then `c * a` only depends on `φ a`. -/
theorem mul_eq_mul_of_apply_eq {a a' : A} (h : φ a = φ a') : c * a = c * a' := by
  rw [← sub_eq_zero, ← mul_sub]
  refine hc _ ?_
  rw [sub_eq_add_neg, map_add, h, ← map_add, add_neg_cancel, map_zero]

/-- Multiplication by an element `c` killing the kernel of a surjective algebra map `φ`, descended
along `φ`: the linear map sending `φ a` to `c * a` (`AlgHom.liftMulLeft_apply`). -/
noncomputable def liftMulLeft : B →ₗ[R] A :=
  φ.toLinearMap.descend hφ (LinearMap.mulLeft R c) fun _ _ ↦ φ.mul_eq_mul_of_apply_eq c hc

/-- The descended multiplication sends `φ a` to `c * a`. Since `φ` is surjective, this
characterizes it (`AlgHom.eq_liftMulLeft`). -/
@[simp]
theorem liftMulLeft_apply (a : A) : φ.liftMulLeft hφ c hc (φ a) = c * a :=
  φ.toLinearMap.descend_apply hφ _ _ a

/-- The descended multiplication is the only linear map sending `φ a` to `c * a`. -/
theorem eq_liftMulLeft {f : B →ₗ[R] A} (hf : ∀ a, f (φ a) = c * a) :
    f = φ.liftMulLeft hφ c hc :=
  φ.toLinearMap.descend_unique hφ _ _ f (LinearMap.ext hf)

/-- The descended multiplication sends `1` to `c`. -/
@[simp]
theorem liftMulLeft_one : φ.liftMulLeft hφ c hc 1 = c := by
  rw [← map_one φ, liftMulLeft_apply, mul_one]

/-- Applying `φ` after the descended multiplication is multiplication by `φ c`. -/
theorem apply_liftMulLeft (b : B) : φ (φ.liftMulLeft hφ c hc b) = φ c * b := by
  obtain ⟨a, rfl⟩ := hφ b
  rw [liftMulLeft_apply, map_mul]

/-- The projection formula: for commutative `A`, the descended multiplication is linear over `A`,
acting on `B` through `φ`. -/
theorem liftMulLeft_map_mul {A : Type*} [CommRing A] [Algebra R A] (φ : A →ₐ[R] B)
    (hφ : Function.Surjective φ) (c : A) (hc : ∀ a, φ a = 0 → c * a = 0) (a : A) (b : B) :
    φ.liftMulLeft hφ c hc (φ a * b) = a * φ.liftMulLeft hφ c hc b := by
  obtain ⟨b, rfl⟩ := hφ b
  rw [← map_mul, liftMulLeft_apply, liftMulLeft_apply, mul_left_comm]

end AlgHom
