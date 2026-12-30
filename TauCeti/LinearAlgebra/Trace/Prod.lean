/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Trace

/-!
# Traces of endomorphisms of a product

The trace of an endomorphism `F` of `A × C` is the sum of the traces of its two diagonal blocks
`fst ∘ F ∘ inl` and `snd ∘ F ∘ inr`; the off-diagonal blocks do not contribute.

An endomorphism `F` of `A × C` that preserves the first summand, acting there as `fA`, and covers
`fC` on the second is *block upper triangular*: its only off-diagonal block is the `C → A` map
`fst ∘ F ∘ inr`. This file records that normal form and the resulting trace identity.

## Main results

* `LinearMap.trace_prod` — the trace of an endomorphism of `A × C` is the sum of the traces of its
  diagonal blocks.
* `LinearMap.trace_eq_add_of_linearEquiv_prod` — the same for an endomorphism of a module
  identified with `A × C` by a linear equivalence, in terms of the values of its diagonal blocks.
* `LinearMap.eq_prodMap_add_inl_comp_snd` — the block upper triangular normal form, over an
  arbitrary semiring.
* `LinearMap.trace_prodMap_add_inl_comp_snd` — the trace of a block upper triangular endomorphism
  is the sum of the traces of its diagonal blocks.

The trace identities need free finite modules over a commutative ring, since that is what Mathlib's
`LinearMap.trace_comp_comm'` requires; the normal form itself needs neither commutativity,
finiteness, nor additive inverses.
-/

public section

namespace LinearMap

/-- An endomorphism of `A × C` that preserves the first summand, acting there as `fA`, and covers
`fC` on the second, is block upper triangular: its only off-diagonal block is `C → A`. -/
theorem eq_prodMap_add_inl_comp_snd {R A C : Type*} [Semiring R]
    [AddCommMonoid A] [Module R A] [AddCommMonoid C] [Module R C]
    {fA : A →ₗ[R] A} {fC : C →ₗ[R] C} (F : (A × C) →ₗ[R] A × C)
    (hinl : F ∘ₗ inl R A C = inl R A C ∘ₗ fA)
    (hsnd : snd R A C ∘ₗ F = fC ∘ₗ snd R A C) :
    F = prodMap fA fC + inl R A C ∘ₗ (fst R A C ∘ₗ F ∘ₗ inr R A C) ∘ₗ snd R A C := by
  have hinl' (a : A) : F (a, 0) = (fA a, 0) := by simpa using congr($hinl a)
  have hsnd' (x : A × C) : (F x).2 = fC x.2 := by simpa using congr($hsnd x)
  ext <;> simp [Prod.mk_zero_zero, hinl', hsnd']

/-- The trace of an endomorphism of `A × C` is the sum of the traces of its diagonal blocks
`fst ∘ F ∘ inl` and `snd ∘ F ∘ inr`; the off-diagonal blocks do not contribute. -/
theorem trace_prod {R A C : Type*} [CommRing R]
    [AddCommGroup A] [Module R A] [Module.Free R A] [Module.Finite R A]
    [AddCommGroup C] [Module R C] [Module.Free R C] [Module.Finite R C]
    (F : (A × C) →ₗ[R] A × C) :
    trace R (A × C) F
      = trace R A (fst R A C ∘ₗ F ∘ₗ inl R A C) + trace R C (snd R A C ∘ₗ F ∘ₗ inr R A C) := by
  -- Split `F = F ∘ (inl ∘ fst + inr ∘ snd)` and cycle each summand.
  have hF : F = (F ∘ₗ inl R A C) ∘ₗ fst R A C + (F ∘ₗ inr R A C) ∘ₗ snd R A C := by
    ext <;> simp [Prod.mk_zero_zero]
  conv_lhs => rw [hF]
  rw [map_add, trace_comp_comm' (F ∘ₗ inl R A C), trace_comp_comm' (F ∘ₗ inr R A C)]

/-- If a linear equivalence `e : V ≃ₗ[R] A × C` transports an endomorphism `F` of `V` to one with
diagonal blocks `fA` and `fC`, the trace of `F` is the sum of the traces of `fA` and `fC`. -/
theorem trace_eq_add_of_linearEquiv_prod {R V A C : Type*} [CommRing R]
    [AddCommGroup V] [Module R V]
    [AddCommGroup A] [Module R A] [Module.Free R A] [Module.Finite R A]
    [AddCommGroup C] [Module R C] [Module.Free R C] [Module.Finite R C]
    (e : V ≃ₗ[R] A × C) {F : V →ₗ[R] V} {fA : A →ₗ[R] A} {fC : C →ₗ[R] C}
    (hA : ∀ a, (e (F (e.symm (a, 0)))).1 = fA a) (hC : ∀ c, (e (F (e.symm (0, c)))).2 = fC c) :
    trace R V F = trace R A fA + trace R C fC := by
  rw [← trace_conj' F e, trace_prod]
  congr 2 <;> ext <;> simp [LinearEquiv.conj_apply, hA, hC]

/-- The trace of a block upper triangular endomorphism of `A × C` is the sum of the traces of its
diagonal blocks `fA` and `fC`; the off-diagonal block `u : C → A` does not contribute. -/
theorem trace_prodMap_add_inl_comp_snd {R A C : Type*} [CommRing R]
    [AddCommGroup A] [Module R A] [Module.Free R A] [Module.Finite R A]
    [AddCommGroup C] [Module R C] [Module.Free R C] [Module.Finite R C]
    (fA : A →ₗ[R] A) (fC : C →ₗ[R] C) (u : C →ₗ[R] A) :
    trace R (A × C) (prodMap fA fC + inl R A C ∘ₗ u ∘ₗ snd R A C)
      = trace R A fA + trace R C fC := by
  rw [trace_prod]
  congr 2 <;> ext <;> simp

end LinearMap
