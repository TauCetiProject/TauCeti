/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LinearDisjoint

/-!
# Linearly disjoint subalgebras and the range of an algebra map

Let `φ : A → B` be an injective map of algebras over a commutative semiring `R`, and let `S` and `T`
be linearly disjoint subalgebras of `A` with `S · T = A`. Multiplication in `B` is then an
isomorphism `φ(S) ⊗ φ(T) ≃ φ(A)`. No algebra is assumed to be commutative.

## Main definitions

* `Subalgebra.LinearDisjoint.mulMapRange`: the isomorphism `φ(S) ⊗ φ(T) ≃ φ(A)`.
-/

public section

open TensorProduct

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
