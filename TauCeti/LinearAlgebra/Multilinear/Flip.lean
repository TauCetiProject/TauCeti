/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Flipping a linear map with values in multilinear maps

A linear map `f : M →ₗ[R] MultilinearMap R E N` is the same as a multilinear map in the arguments
`E` with values in the linear maps `M →ₗ[R] N`. This file provides that flip,
`LinearMap.flipMultilinear`, the algebraic analogue of Mathlib's
`ContinuousLinearMap.flipMultilinear`.

## Main definitions

* `LinearMap.flipMultilinear`: the multilinear map `m ↦ (x ↦ f x m)` with values in linear maps.
-/

public section

namespace LinearMap

variable {R ι M N : Type*} {E : ι → Type*} [CommSemiring R] [∀ i, AddCommMonoid (E i)]
  [∀ i, Module R (E i)] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

/-- Flipping a linear map `f` with values in multilinear maps: the multilinear map sending the
arguments `m` to the linear map `x ↦ f x m`. This is the algebraic analogue of
`ContinuousLinearMap.flipMultilinear`. -/
def flipMultilinear (f : M →ₗ[R] MultilinearMap (RingHom.id R) E N) :
    MultilinearMap (RingHom.id R) E (M →ₗ[R] N) where
  toFun m :=
    { toFun x := f x m
      map_add' x y := by simp
      map_smul' c x := by simp }
  map_update_add' m i u v := LinearMap.ext fun x => (f x).map_update_add m i u v
  map_update_smul' m i c u := LinearMap.ext fun x => (f x).map_update_smul m i c u

@[simp]
theorem flipMultilinear_apply_apply (f : M →ₗ[R] MultilinearMap (RingHom.id R) E N)
    (m : ∀ i, E i) (x : M) : f.flipMultilinear m x = f x m :=
  (rfl)

end LinearMap
