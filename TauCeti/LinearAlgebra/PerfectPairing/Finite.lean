/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.PerfectPairing.Basic

/-!
# Finiteness of perfect pairings

If `p : M × N → R` is a perfect pairing and the scalars `R` and the module `M` are finite sets,
then so is `N`: the map `N → (M → R)` sending `y` to `x ↦ p x y` is injective.

Over a field, perfectly paired spaces are finite-dimensional
(`LinearMap.IsPerfPair.finiteDimensional_left` and `LinearMap.IsPerfPair.finiteDimensional_right`)
and have equal dimension.
Thus a linear map between them is bijective exactly when it is injective
(`LinearMap.bijective_iff_injective_of_isPerfPair`).
-/

public section

namespace LinearMap

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [AddCommMonoid N] [Module R M]
  [Module R N]

/-- The right module of a perfect pairing over finite scalars with a finite left module is
finite. -/
theorem IsPerfPair.finite_right (p : M →ₗ[R] N →ₗ[R] R) [p.IsPerfPair] [Finite R] [Finite M] :
    Finite N :=
  Finite.of_injective (fun y ↦ ⇑(p.flip y))
    (DFunLike.coe_injective.comp (IsPerfPair.bijective_right p).injective)

variable {K : Type*} [Field K] [Module K M] [Module K N]

/-- The left space of a perfect pairing over a field is finite-dimensional. -/
theorem IsPerfPair.finiteDimensional_left {B : M →ₗ[K] N →ₗ[K] K} (h : B.IsPerfPair) :
    Module.Finite K M := by
  let : AddCommGroup M := Module.addCommMonoidToAddCommGroup K
  have : Module.IsReflexive K M := .of_isPerfPair B
  infer_instance

/-- The right space of a perfect pairing over a field is finite-dimensional. -/
theorem IsPerfPair.finiteDimensional_right {B : M →ₗ[K] N →ₗ[K] K} (h : B.IsPerfPair) :
    Module.Finite K N :=
  h.flip.finiteDimensional_left

/-- A linear map between perfectly paired vector spaces is bijective iff it is injective. -/
theorem bijective_iff_injective_of_isPerfPair (f : M →ₗ[K] N)
    {B : N →ₗ[K] M →ₗ[K] K} (h : B.IsPerfPair) :
    Function.Bijective f ↔ Function.Injective f := by
  let : AddCommGroup M := Module.addCommMonoidToAddCommGroup K
  let : AddCommGroup N := Module.addCommMonoidToAddCommGroup K
  have := h.finiteDimensional_left
  have := h.finiteDimensional_right
  have hd := (Module.finrank_of_isPerfPair B).symm
  rw [Function.Bijective, ← injective_iff_surjective_of_finrank_eq_finrank hd, and_self]

end LinearMap
