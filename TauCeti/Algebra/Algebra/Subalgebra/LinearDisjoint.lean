/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.LinearDisjoint

/-!
# Linearly disjoint subalgebras and the range of an algebra map

Let `φ : A → B` be an injective map of algebras over a commutative ring `R`, and let `S` and `T` be
linearly disjoint subalgebras of `A` with `S · T = A`. Multiplication in `B` is then an isomorphism
`φ(S) ⊗ φ(T) ≃ φ(A)`. No algebra is assumed to be commutative.

## Main definitions and results

* `Subalgebra.mulEquivRange`: the isomorphism `φ(S) ⊗ φ(T) ≃ φ(A)`.
* `AlgHom.range_inf_map_range`: the intersection of `φ(A)` with its image under an automorphism
  of `B`, as the image of a subalgebra of `A`.
-/

public section

open TensorProduct

variable {R A B : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]

/-- If `S` consists of the `x` with `e⁻¹(φ x) ∈ φ(A)`, then `φ(A) ∩ e(φ(A)) = φ(S)`. -/
theorem AlgHom.range_inf_map_range {φ : A →ₐ[R] B} {e : B ≃ₐ[R] B} {S : Subalgebra R A}
    (h : ∀ x, e.symm (φ x) ∈ φ.range ↔ x ∈ S) :
    φ.range ⊓ φ.range.map (e : B →ₐ[R] B) = S.map φ := by
  ext u
  simp only [Algebra.mem_inf, Subalgebra.mem_map, AlgEquiv.coe_toAlgHom]
  constructor
  · rintro ⟨hu, v, hv, rfl⟩
    obtain ⟨x, hx⟩ := (AlgHom.mem_range _).1 hu
    exact ⟨x, (h x).1 (by rwa [hx, e.symm_apply_apply]), hx⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨φ.mem_range_self x, _, (h x).2 hx, e.apply_symm_apply _⟩

/-- Multiplication `S' ⊗ T' ≃ φ(A)`, where `S'` and `T'` are the images under the injective map
`φ : A → B` of linearly disjoint subalgebras `S` and `T` with `S · T = A`. -/
noncomputable def Subalgebra.mulEquivRange {φ : A →ₐ[R] B} (hφ : Function.Injective φ)
    {S T : Subalgebra R A} {S' T' : Subalgebra R B} (hS : S' = S.map φ) (hT : T' = T.map φ)
    (hd : (Subalgebra.toSubmodule S).LinearDisjoint (Subalgebra.toSubmodule T))
    (ht : Subalgebra.toSubmodule S * Subalgebra.toSubmodule T = ⊤) :
    S' ⊗[R] T' ≃ₗ[R] φ.range :=
  have hd' : (Subalgebra.toSubmodule S').LinearDisjoint (Subalgebra.toSubmodule T') := by
    rw [hS, hT, Subalgebra.map_toSubmodule, Subalgebra.map_toSubmodule]
    exact hd.map φ hφ
  have ht' : Subalgebra.toSubmodule S' * Subalgebra.toSubmodule T' =
      Subalgebra.toSubmodule φ.range := by
    rw [hS, hT, Subalgebra.map_toSubmodule, Subalgebra.map_toSubmodule, ← Submodule.map_mul, ht,
      ← Algebra.map_top, Subalgebra.map_toSubmodule, Algebra.top_toSubmodule]
  (TensorProduct.congr (Subalgebra.toSubmoduleEquiv S').symm
    (Subalgebra.toSubmoduleEquiv T').symm).trans
      (hd'.mulMap.trans ((LinearEquiv.ofEq _ _ ht').trans (Subalgebra.toSubmoduleEquiv _)))

@[simp]
theorem Subalgebra.coe_mulEquivRange_tmul {φ : A →ₐ[R] B} (hφ : Function.Injective φ)
    {S T : Subalgebra R A} {S' T' : Subalgebra R B} (hS : S' = S.map φ) (hT : T' = T.map φ)
    (hd : (Subalgebra.toSubmodule S).LinearDisjoint (Subalgebra.toSubmodule T))
    (ht : Subalgebra.toSubmodule S * Subalgebra.toSubmodule T = ⊤) (x : S') (y : T') :
    (Subalgebra.mulEquivRange hφ hS hT hd ht (x ⊗ₜ y) : B) = x * y := (rfl)
