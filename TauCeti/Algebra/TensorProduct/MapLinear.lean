/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Tensor products of algebra maps as linear maps

The tensor product `Algebra.TensorProduct.map f g` of two algebra maps is, as a function, the
tensor product `TensorProduct.map` of their underlying linear maps. This file records that
identity pointwise. Combined with `TensorProduct.map_map` it evaluates a tensor product of linear
maps applied after a tensor product of algebra maps, which is the form needed to evaluate linear
functionals on one tensor factor after an algebra map has been applied to the other.

The tensor product of two algebra maps does not depend on the base ring over which the first one is
regarded as an algebra map (`Algebra.TensorProduct.map_restrictScalars_left_apply`). In particular,
tensoring a `k`-algebra map on the right factor with the identity
on a `k`-algebra `L` is independent of whether the identity is viewed as a `k`-algebra map or as an
algebra map over an intermediate `k`-algebra, such as `L` itself if it is commutative
(`Algebra.TensorProduct.map_id_left_restrictScalars_apply`): both send a pure tensor `l ⊗ₜ x` to
`l ⊗ₜ f x`.
-/

public section

open scoped TensorProduct

namespace Algebra.TensorProduct

variable {R A B C D : Type*} [CommSemiring R] [Semiring A] [Semiring B] [Semiring C] [Semiring D]
  [Algebra R A] [Algebra R B] [Algebra R C] [Algebra R D]

/-- The tensor product of two algebra maps acts as the tensor product of their underlying linear
maps. -/
theorem map_apply_eq_map (f : A →ₐ[R] C) (g : B →ₐ[R] D) (z : A ⊗[R] B) :
    map f g z = _root_.TensorProduct.map f.toLinearMap g.toLinearMap z := by
  rw [← AlgHom.toLinearMap_apply, toLinearMap_map, TensorProduct.AlgebraTensorModule.map_eq]

/-- The tensor product of an algebra map `f` over an `R`-algebra `S` with an algebra map over `R`
does not depend on whether `f` is viewed as an algebra map over `S` or over `R`. -/
@[simp]
theorem map_restrictScalars_left_apply {S : Type*} [CommSemiring S] [Algebra R S] [Algebra S A]
    [IsScalarTower R S A] [Algebra S C] [IsScalarTower R S C] (f : A →ₐ[S] C) (g : B →ₐ[R] D)
    (z : A ⊗[R] B) : map (f.restrictScalars R) g z = map f g z := by
  induction z with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b => simp

section MapId

variable {k A B : Type*} [CommSemiring k] [Semiring A] [Semiring B] [Algebra k A] [Algebra k B]
  (L : Type*) [Semiring L] [Algebra k L]

/-- Tensoring a `k`-algebra map `f : A →ₐ[k] B` on the right factor with the identity on a
`k`-algebra `L` agrees, pointwise, whether the identity is viewed as the identity `AlgHom.id S L`
over a `k`-algebra `S` over which `L` is an algebra, for instance over `S = L` if `L` is
commutative, or as the `k`-algebra identity `AlgHom.id k L`: both send a pure tensor `l ⊗ₜ x` to
`l ⊗ₜ f x`. -/
theorem map_id_left_restrictScalars_apply {S : Type*} [CommSemiring S] [Algebra k S] [Algebra S L]
    [IsScalarTower k S L] (f : A →ₐ[k] B) (x : L ⊗[k] A) :
    Algebra.TensorProduct.map (AlgHom.id S L) f x =
      Algebra.TensorProduct.map (AlgHom.id k L) f x := by
  have h : (AlgHom.id S L).restrictScalars k = AlgHom.id k L := AlgHom.ext fun l ↦ by simp
  rw [← map_restrictScalars_left_apply, h]

end MapId

end Algebra.TensorProduct
