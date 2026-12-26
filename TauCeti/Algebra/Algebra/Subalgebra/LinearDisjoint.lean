/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LinearDisjoint

/-!
# Linearly disjoint subalgebras

Let `S` and `T` be linearly disjoint submodules of an algebra over a commutative ring `R`, with `T`
flat. A family in `S` which is linearly independent over `R` is then linearly independent over `T`:
`Σ mₖ tₖ = 0` with `tₖ ∈ T` implies `tₖ = 0` for all `k`.

Let `φ : A → B` be an injective map of algebras over a commutative semiring `R`, and let `S` and `T`
be linearly disjoint subalgebras of `A` with `S · T = A`. Multiplication in `B` is then an
isomorphism `φ(S) ⊗ φ(T) ≃ φ(A)`. No algebra is assumed to be commutative.

## Main definitions

* `Subalgebra.LinearDisjoint.mulMapRange`: the isomorphism `φ(S) ⊗ φ(T) ≃ φ(A)`.

## Main results

* `Submodule.LinearDisjoint.eq_zero_of_finsuppSum_mul_eq_zero`,
  `Subalgebra.LinearDisjoint.eq_zero_of_finsuppSum_mul_eq_zero`: the linear independence over `T`.
-/

public section

open TensorProduct

/-- If `S` and `T` are linearly disjoint submodules and `T` is flat, then a relation `Σ mₖ tₖ = 0`
between linearly independent `mₖ ∈ S`, with coefficients `tₖ ∈ T`, is trivial. -/
theorem Submodule.LinearDisjoint.eq_zero_of_finsuppSum_mul_eq_zero {R A κ : Type*} [CommRing R]
    [Ring A] [Algebra R A] {S T : Submodule R A} [Module.Flat R T] (h : S.LinearDisjoint T)
    {m : κ → A} (hmS : ∀ k, m k ∈ S) (hm : LinearIndependent R m) {a : κ →₀ T}
    (ha : (a.sum fun k t => m k * (t : A)) = 0) : a = 0 := by
  have hm' : LinearIndependent R fun k => (⟨m k, hmS k⟩ : S) := .of_comp S.subtype hm
  refine LinearMap.ker_eq_bot'.mp (h.linearIndependent_left_of_flat hm') a ?_
  rw [Submodule.mulLeftMap_apply, ← ha]

/-- If `S` and `T` are linearly disjoint subalgebras and `T` is flat, then a relation `Σ mₖ tₖ = 0`
between linearly independent `mₖ ∈ S`, with coefficients `tₖ ∈ T`, is trivial. -/
theorem Subalgebra.LinearDisjoint.eq_zero_of_finsuppSum_mul_eq_zero {R A κ : Type*} [CommRing R]
    [Ring A] [Algebra R A] {S T : Subalgebra R A} [Module.Flat R T] (h : S.LinearDisjoint T)
    {m : κ → A} (hmS : ∀ k, m k ∈ S) (hm : LinearIndependent R m) {a : κ →₀ T}
    (ha : (a.sum fun k t => m k * (t : A)) = 0) : a = 0 :=
  have : Module.Flat R (Subalgebra.toSubmodule T) := ‹Module.Flat R T›
  Submodule.LinearDisjoint.eq_zero_of_finsuppSum_mul_eq_zero (S := Subalgebra.toSubmodule S)
    (T := Subalgebra.toSubmodule T) h hmS hm ha

namespace Subalgebra.LinearDisjoint

variable {R A B : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]
  {S T : Subalgebra R A} {S' T' : Subalgebra R B} {φ : A →ₐ[R] B}

/-- Multiplication `S' ⊗ T' ≃ φ(A)`, where `S'` and `T'` are the images under the injective map
`φ : A → B` of linearly disjoint subalgebras `S` and `T` with `S · T = A`. -/
noncomputable def mulMapRange (hd : S.LinearDisjoint T) (hφ : Function.Injective φ)
    (hS : S' = S.map φ) (hT : T' = T.map φ)
    (ht : Subalgebra.toSubmodule S * Subalgebra.toSubmodule T = ⊤) :
    S' ⊗[R] T' ≃ₗ[R] φ.range :=
  have hd' : S'.LinearDisjoint T' := hS ▸ hT ▸ hd.map φ hφ
  have ht' : Subalgebra.toSubmodule S' * Subalgebra.toSubmodule T' =
      Subalgebra.toSubmodule φ.range := by
    rw [hS, hT, Subalgebra.map_toSubmodule, Subalgebra.map_toSubmodule, ← Submodule.map_mul, ht,
      ← Algebra.map_top, Subalgebra.map_toSubmodule, Algebra.top_toSubmodule]
  (TensorProduct.congr (Subalgebra.toSubmoduleEquiv S').symm
    (Subalgebra.toSubmoduleEquiv T').symm).trans
      (Submodule.LinearDisjoint.mulMap hd' |>.trans
        ((LinearEquiv.ofEq _ _ ht').trans (Subalgebra.toSubmoduleEquiv _)))

@[simp]
theorem coe_mulMapRange_tmul (hd : S.LinearDisjoint T) (hφ : Function.Injective φ)
    (hS : S' = S.map φ) (hT : T' = T.map φ)
    (ht : Subalgebra.toSubmodule S * Subalgebra.toSubmodule T = ⊤) (x : S') (y : T') :
    (hd.mulMapRange hφ hS hT ht (x ⊗ₜ y) : B) = x * y := (rfl)

end Subalgebra.LinearDisjoint
