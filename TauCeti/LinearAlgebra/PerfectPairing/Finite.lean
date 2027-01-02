/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.PerfectPairing.Basic
import TauCeti.LinearAlgebra.FreeModule.Int

/-!
# Finiteness of perfect pairings

If `p : M × N → R` is a perfect pairing and the scalars `R` and the module `M` are finite sets,
then so is `N`: the map `N → (M → R)` sending `y` to `x ↦ p x y` is injective.

Over a field, perfectly paired spaces are finite-dimensional
(`LinearMap.IsPerfPair.finiteDimensional_left` and `LinearMap.IsPerfPair.finiteDimensional_right`)
and have equal dimension.
Thus a linear map between them is bijective exactly when it is injective
(`LinearMap.bijective_iff_injective_of_isPerfPair`).

Over `ℤ`, the two lattices of a perfect pairing have the same rank. So if `M × N → ℤ` and
`M' × N' → ℤ` are perfect pairings of finitely generated abelian groups, then injective maps
`M → M'` and `N' → N` have images of finite index
(`LinearMap.finiteIndex_range_left_of_isPerfPair` and
`LinearMap.finiteIndex_range_right_of_isPerfPair`).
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

section Int

variable {M N M' N' : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup M'] [AddCommGroup N']
  [Module.Finite ℤ M'] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair] (q : M' →ₗ[ℤ] N' →ₗ[ℤ] ℤ)
  [q.IsPerfPair] {u : M →ₗ[ℤ] M'} {v : N' →ₗ[ℤ] N}

include p q

/-- Let `M × N → ℤ` and `M' × N' → ℤ` be perfect pairings with `M'` finitely generated. If
`u : M → M'` and some map `N' → N` are injective, then the image of `u` has finite index. -/
theorem finiteIndex_range_left_of_isPerfPair (hu : Function.Injective u)
    (hv : Function.Injective v) : u.range.toAddSubgroup.FiniteIndex := by
  have : Module.IsReflexive ℤ M := .of_isPerfPair p
  have : Module.IsReflexive ℤ M' := .of_isPerfPair q
  have : Module.Finite ℤ M := .of_injective u hu
  have : Module.Finite ℤ N := .equiv p.flip.toPerfPair.symm
  refine finiteIndex_range_of_injective hu ((finrank_le_finrank_of_injective hu).antisymm ?_)
  rw [Module.finrank_of_isPerfPair p, Module.finrank_of_isPerfPair q]
  exact finrank_le_finrank_of_injective hv

/-- Let `M × N → ℤ` and `M' × N' → ℤ` be perfect pairings with `M'` finitely generated. If some map
`M → M'` and `v : N' → N` are injective, then the image of `v` has finite index. -/
theorem finiteIndex_range_right_of_isPerfPair (hu : Function.Injective u)
    (hv : Function.Injective v) : v.range.toAddSubgroup.FiniteIndex := by
  have : Module.IsReflexive ℤ M := .of_isPerfPair p
  have : Module.Finite ℤ M := .of_injective u hu
  have : Module.Finite ℤ N := .equiv p.flip.toPerfPair.symm
  exact finiteIndex_range_left_of_isPerfPair q.flip p.flip hv hu

end Int

end LinearMap
