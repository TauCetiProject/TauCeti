/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Maps
public import TauCeti.LinearAlgebra.TensorProduct.Basic

/-!
# Tensor products of algebra maps as linear maps

The tensor product `Algebra.TensorProduct.map f g` of two algebra maps is, as a function, the
tensor product `TensorProduct.map` of their underlying linear maps. This file records that
identity pointwise. Combined with `TensorProduct.map_map` it evaluates a tensor product of linear
maps applied after a tensor product of algebra maps, which is the form needed to evaluate linear
functionals on one tensor factor after an algebra map has been applied to the other.

This file also records that tensoring a `k`-algebra map on the right factor with the identity
on a `k`-algebra `L` is independent of whether the identity is viewed as an `L`-algebra map or
as a `k`-algebra map (`Algebra.TensorProduct.map_id_left_restrictScalars_apply`): both send a pure
tensor `l ⊗ₜ x` to `l ⊗ₜ f x`.

Finally, contracting the right factor with a functional commutes with applying an algebra map to
the left factor (`LinearMap.tensorComponent_map_algHom_id`).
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

section MapId

variable {k A B : Type*} [CommSemiring k] [Semiring A] [Semiring B] [Algebra k A] [Algebra k B]
  (L : Type*) [CommSemiring L] [Algebra k L]

/-- Tensoring a `k`-algebra map `f : A →ₐ[k] B` on the right factor with the identity on a
`k`-algebra `L` agrees, pointwise, whether the identity is viewed as the `L`-algebra identity
`AlgHom.id L L` or as the `k`-algebra identity `AlgHom.id k L`: both send a pure tensor
`l ⊗ₜ x` to `l ⊗ₜ f x`. -/
theorem map_id_left_restrictScalars_apply (f : A →ₐ[k] B) (x : L ⊗[k] A) :
    Algebra.TensorProduct.map (AlgHom.id L L) f x =
      Algebra.TensorProduct.map (AlgHom.id k L) f x := by
  induction x using TensorProduct.inductionOn with
  | tmul l a => simp
  | add x y hx hy => simp [hx, hy]

end MapId

end Algebra.TensorProduct

/-- Contracting the right factor with a functional commutes with applying an algebra map to the
left factor. -/
@[simp]
theorem LinearMap.tensorComponent_map_algHom_id {R A A' C : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] [Semiring A'] [Algebra R A'] [Semiring C] [Algebra R C] (φ : Module.Dual R C)
    (f : A →ₐ[R] A') (y : A ⊗[R] C) :
    LinearMap.tensorComponent φ (Algebra.TensorProduct.map f (AlgHom.id R C) y) =
      f (LinearMap.tensorComponent φ y) := by
  rw [Algebra.TensorProduct.map_apply_eq_map, LinearMap.tensorComponent_map]
  simp
